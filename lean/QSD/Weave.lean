/-
Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
Licensed under CC-BY-4.0 (no patent license granted); see ../../LICENSE.

Quantitative Symbolic Dynamics (QSD) — Compound Weave Algebra, Transduction Routing,
and Output-Policy Capacity Laws.

Machine-checked formalization of:
1. The four-grade coupling ladder (`mixture < parallel < dataflow < interlocked`).
2. Monotone multi-component weaves on a shared union carrier (`MonotoneComponent`),
   proving extensiveness, monotonicity, Knaster–Tarski leastness of iterated closure from `∅`,
   and component-permutation invariance of joint fixed points (`weaveFixed_perm_iff`).
3. Acyclic dataflow reduction (`acyclic_two_stage_dataflow_fixed`): on a two-stage acyclic
   weave where component 1 is inert to component 2's added vocabulary, sequential topological
   evaluation reaches a joint fixed point in a single pass.
4. Cross-kernel stratification vs. negative-cycle non-stratifiability
   (`no_stratification_for_negative_cycle`).
5. The Three-Way `D ∘ N_θ` Operational-Equivalence Routing Partition (`classifyVariation`)
   and the Inert-Load Counterexample proving why label-invariance alone cannot separate
   `surfaceDial` from `thetaOpFactor`.
6. The Output-Policy Conflict Capacity Collision Theorem (`unkeyed_policy_conflict_impossible`
   vs. `keyed_policy_readout_consistent`).
-/

import Std
import QSD.Carriers
import QSD.EpochI

namespace QSD.Weave

open QSD
open QSD.EpochI

/-! ## 1. The Four-Grade Weave Coupling Ladder -/

inductive CouplingGrade where
  | mixture     -- grade 0: disjoint items exercising distinct single operations
  | parallel    -- grade 1: shared item surface, zero cross-component port edges
  | dataflow    -- grade 2: acyclic port DAG (topological single-pass evaluation)
  | interlocked -- grade 3: cyclic monotone or cross-kernel stratified non-monotone weave
  deriving DecidableEq, Repr

def CouplingGrade.rank : CouplingGrade → Nat
  | .mixture     => 0
  | .parallel    => 1
  | .dataflow    => 2
  | .interlocked => 3

theorem couplingGrade_rank_injective {g₁ g₂ : CouplingGrade}
    (h : g₁.rank = g₂.rank) : g₁ = g₂ := by
  cases g₁ <;> cases g₂ <;> simp [CouplingGrade.rank] at h <;> rfl

/-! ## 2. Monotone Union-Carrier Weave Composition & Permutation Invariance -/

/-- A monotone, extensive component closure operator over a union carrier `U → Prop`. -/
structure MonotoneComponent (U : Type) where
  step      : (U → Prop) → (U → Prop)
  extensive : ∀ S x, S x → step S x
  monotone  : ∀ {S T}, (∀ x, S x → T x) → ∀ x, step S x → step T x

namespace MonotoneComponent

variable {U : Type}

/-- Sequential application of a finite list of monotone components over `S`. -/
def weavePass : List (MonotoneComponent U) → (U → Prop) → (U → Prop)
  | [], S      => S
  | c :: cs, S => weavePass cs (c.step S)

theorem weavePass_extensive (cs : List (MonotoneComponent U)) (S : U → Prop) :
    ∀ x, S x → weavePass cs S x := by
  induction cs generalizing S with
  | nil => intro _ hx; exact hx
  | cons c cs ih =>
      intro x hx
      exact ih (c.step S) x (c.extensive S x hx)

theorem weavePass_monotone (cs : List (MonotoneComponent U))
    {S T : U → Prop} (hST : ∀ x, S x → T x) :
    ∀ x, weavePass cs S x → weavePass cs T x := by
  induction cs generalizing S T with
  | nil => exact hST
  | cons c cs ih =>
      exact ih (fun x hx => c.monotone hST x hx)

/-- `k`-round iterated weave evaluation starting from the empty union carrier. -/
def weaveIter (cs : List (MonotoneComponent U)) : Nat → (U → Prop)
  | 0     => fun _ => False
  | k + 1 => weavePass cs (weaveIter cs k)

/-- A set `F` is a joint fixed point of `cs` when `weavePass cs F` adds nothing outside `F`. -/
def IsWeaveFixed (cs : List (MonotoneComponent U)) (F : U → Prop) : Prop :=
  ∀ x, weavePass cs F x → F x

/-- **Knaster–Tarski Leastness of Monotone Weave Iteration:**
    Every finite iterate `weaveIter cs k` from `∅` is contained in every joint fixed point `F`. -/
theorem weaveIter_subset_of_fixedPoint (cs : List (MonotoneComponent U))
    {F : U → Prop} (hFix : IsWeaveFixed cs F) (k : Nat) :
    ∀ x, weaveIter cs k x → F x := by
  induction k with
  | zero => intro _ hx; exact hx.elim
  | succ k ih =>
      intro x hx
      exact hFix x (weavePass_monotone cs ih x hx)

/-- Characterization of Joint Fixed Points: because every component is extensive,
    `F` is fixed under the sequential pass `weavePass cs` if and only if `F` is
    simultaneously closed under every individual component `c ∈ cs`. -/
theorem isWeaveFixed_iff_forall_mem (cs : List (MonotoneComponent U)) (F : U → Prop) :
    IsWeaveFixed cs F ↔ ∀ c ∈ cs, ∀ x, c.step F x → F x := by
  induction cs with
  | nil =>
      constructor
      · intro _ c hc; cases hc
      · intro _ _ hx; exact hx
  | cons c cs ih =>
      constructor
      · intro hFix d hd x hdx
        cases hd with
        | head =>
            exact hFix x (weavePass_extensive cs (c.step F) x hdx)
        | tail _ hMem =>
            have hTailFix : IsWeaveFixed cs F := fun y hy =>
              hFix y (weavePass_monotone cs (fun z hz => c.extensive F z hz) y hy)
            exact ih.mp hTailFix d hMem x hdx
      · intro hAll x hx
        have hcSub : ∀ y, c.step F y → F y := hAll c (List.Mem.head _)
        have hTailFix : IsWeaveFixed cs F :=
          ih.mpr (fun d hd => hAll d (List.Mem.tail _ hd))
        exact hTailFix x (weavePass_monotone cs hcSub x hx)

/-- **Order-Independence Theorem (Permutation Invariance of Joint Fixed Points):**
    Permuting the component evaluation order (`cs₁.Perm cs₂`) preserves the exact set
    of joint fixed points, hence the unique least fixed point `Cl_W`. -/
theorem weaveFixed_perm_iff {cs₁ cs₂ : List (MonotoneComponent U)}
    (hPerm : cs₁.Perm cs₂) (F : U → Prop) :
    IsWeaveFixed cs₁ F ↔ IsWeaveFixed cs₂ F := by
  rw [isWeaveFixed_iff_forall_mem, isWeaveFixed_iff_forall_mem]
  constructor
  · intro h1 c hc2; exact h1 c (hPerm.mem_iff.mpr hc2)
  · intro h2 c hc1; exact h2 c (hPerm.mem_iff.mp hc1)

/-- **Acyclic Dataflow Corollary:**
    Suppose `c₁` and `c₂` are idempotent monotone closures (`cᵢ.step (cᵢ.step S) ⊆ cᵢ.step S`),
    and the port graph is acyclic `c₁ → c₂` (`c₁` is inert to atoms added by `c₂`:
    `c₁.step (c₂.step (c₁.step S)) ⊆ c₂.step (c₁.step S)`). Then single-pass topological
    evaluation `D := c₂.step (c₁.step S)` is already a joint fixed point of `[c₁, c₂]`. -/
theorem acyclic_two_stage_dataflow_fixed (c₁ c₂ : MonotoneComponent U) (S : U → Prop)
    (hIdem₂ : ∀ T x, c₂.step (c₂.step T) x → c₂.step T x)
    (hAcyclic : ∀ x, c₁.step (c₂.step (c₁.step S)) x → c₂.step (c₁.step S) x) :
    IsWeaveFixed [c₁, c₂] (c₂.step (c₁.step S)) := by
  rw [isWeaveFixed_iff_forall_mem]
  intro c hc x hx
  cases hc with
  | head => exact hAcyclic x hx
  | tail _ hc' =>
      cases hc' with
      | head => exact hIdem₂ (c₁.step S) x hx
      | tail _ hNil => cases hNil

end MonotoneComponent

/-! ## 3. Cross-Kernel Stratification & Negative-Cycle Impossibility -/

/-- A directed port dependency edge in an interlocked weave: `negative = true` when the
    target component consults absence/defeat (`NAF/stratified` or `grounded` via `ι`). -/
structure WeaveEdge (Comp : Type) where
  source   : Comp
  target   : Comp
  negative : Bool
  deriving DecidableEq, Repr

/-- Valid cross-kernel stratum assignment `σ : Comp → Nat`:
    positive ports satisfy `σ(source) ≤ σ(target)`;
    negative ports require strict elevation `σ(source) + 1 ≤ σ(target)`. -/
def ValidWeaveStratification {Comp : Type} (edges : List (WeaveEdge Comp))
    (σ : Comp → Nat) : Prop :=
  ∀ e ∈ edges,
    if e.negative then σ e.source + 1 ≤ σ e.target
    else σ e.source ≤ σ e.target

/-- **Cross-Kernel Negative-Cycle Non-Stratifiability Theorem:**
    If component `a` feeds a negative edge into `b` (`a →⁻ b`, consulting absence/defeat)
    and `b` feeds an edge back into `a` (`b → a`, positive or negative), no valid
    cross-kernel stratification exists (`WeaveNonStratifiableError` is mathematically forced). -/
theorem no_stratification_for_negative_cycle {Comp : Type}
    {edges : List (WeaveEdge Comp)} {a b : Comp} {negBA : Bool}
    (hAB : { source := a, target := b, negative := true } ∈ edges)
    (hBA : { source := b, target := a, negative := negBA } ∈ edges)
    (σ : Comp → Nat) (hValid : ValidWeaveStratification edges σ) : False := by
  have h1 := hValid _ hAB
  simp at h1
  have h2 := hValid _ hBA
  cases negBA <;> simp at h2 <;> omega

/-! ## 4. Three-Way `D ∘ N_θ` Operational-Equivalence Routing & Inert-Load Witness -/

/-- Three-way classification of perturbations around an owned structure `G`. -/
inductive VariationRoute where
  | surfaceDial        -- D(N_θ(G)) ≈_op G (structure preserved, surface varies)
  | thetaOpFactor      -- vocabulary valid, G' ≉_op G (derived structure/load varies within sorts)
  | candidateOperation -- outside sorts vocabulary or violates existing operator law
  deriving DecidableEq, Repr

/-- Exhaustive, deterministic routing function from `(vocabValid, opEquivalent)`. -/
def classifyVariation (vocabValid opEquivalent : Bool) : VariationRoute :=
  if !vocabValid then .candidateOperation
  else if opEquivalent then .surfaceDial
  else .thetaOpFactor

theorem classifyVariation_partition (vocabValid opEquivalent : Bool) :
    (classifyVariation vocabValid opEquivalent = .surfaceDial ↔
      vocabValid = true ∧ opEquivalent = true) ∧
    (classifyVariation vocabValid opEquivalent = .thetaOpFactor ↔
      vocabValid = true ∧ opEquivalent = false) ∧
    (classifyVariation vocabValid opEquivalent = .candidateOperation ↔
      vocabValid = false) := by
  cases vocabValid <;> cases opEquivalent <;> simp [classifyVariation]

/-- **Inert-Load Counterexample (Why Label-Invariance ≠ Dial Admissibility):**
    Adding a closure-inert distractor premise preserves the oracle's queried boolean label
    (`query(Cl(S ∪ Δ), q) = query(Cl(S), q)` when `q ∉ Δ`), yet changes the underlying
    operational structure (`|S ∪ Δ| ≠ |S|`), routing to `.thetaOpFactor` rather than `.surfaceDial`. -/
structure ToyHornInstance where
  supportFactPresent : Bool
  inertDistractorCount : Nat
  deriving DecidableEq, Repr

def toyOracleLabel (inst : ToyHornInstance) : Bool :=
  inst.supportFactPresent

def toyOpEquivalent (g₁ g₂ : ToyHornInstance) : Bool :=
  decide (g₁ = g₂)

theorem inert_load_preserves_label_but_routes_to_thetaOpFactor :
    let base : ToyHornInstance := ⟨true, 0⟩
    let loaded : ToyHornInstance := ⟨true, 3⟩
    toyOracleLabel base = toyOracleLabel loaded ∧
    classifyVariation true (toyOpEquivalent base loaded) = .thetaOpFactor := by
  decide

/-! ## 5. Output-Policy Conflict Capacity Law -/

/-- **Unkeyed Output-Policy Conflict Collision Theorem:**
    Suppose an internal geometric representation `g : G` faithfully encodes a deductive
    closure state `(posHit, negHit) = (false, false)` (an unproven atom). No single
    unkeyed readout function `ρ : G → Option PolicyLabel` can simultaneously satisfy both
    `closedBinary` (`some .falseLabel`) and `openTernary` (`some .unknownLabel`) on `g`. -/
theorem unkeyed_policy_conflict_impossible {G : Type} (g : G)
    (ρ : G → Option PolicyLabel)
    (hClosed : ρ g = applyPolicy false false .closedBinary)
    (hOpen   : ρ g = applyPolicy false false .openTernary) : False := by
  have hEq : applyPolicy false false .closedBinary = applyPolicy false false .openTernary :=
    hClosed.symm.trans hOpen
  exact absurd hEq (by decide)

/-- Conditioning readout on an explicit `PolicyMode` coordinate resolves the collision cleanly
    without mutating the shared internal closure state. -/
def keyedPolicyReadout {G : Type} (hits : G → Bool × Bool) (g : G) (mode : PolicyMode) :
    Option PolicyLabel :=
  applyPolicy (hits g).1 (hits g).2 mode

theorem keyed_policy_readout_consistent {G : Type} (hits : G → Bool × Bool) (g : G)
    (hUnproven : hits g = (false, false)) :
    keyedPolicyReadout hits g .closedBinary = some .falseLabel ∧
    keyedPolicyReadout hits g .openTernary = some .unknownLabel := by
  simp [keyedPolicyReadout, hUnproven, applyPolicy]

/-! ## 6. Contextual Owner Rejoin & Four-Way Return Coherence Gate

When an interpretation `interpret : Owner → PortView` forgets owner-level complement
coordinates, its contextual inverse `rejoinOwner?` retains the original complement and
verifies the entire recovered `PortView`. Any downstream mutation of `PortView` is
fail-closed (`none`) rather than silently overwritten by the retained owner. -/

def rejoinOwner? {Owner PortView : Type} [DecidableEq PortView]
    (interpret : Owner → PortView) (originalComplement : Owner)
    (actualRecovered : PortView) : Option Owner :=
  if actualRecovered = interpret originalComplement then some originalComplement else none

theorem rejoinOwner?_eq_some_iff {Owner PortView : Type} [DecidableEq PortView]
    (interpret : Owner → PortView) (originalComplement recovered : Owner)
    (actualRecovered : PortView) :
    rejoinOwner? interpret originalComplement actualRecovered = some recovered ↔
      recovered = originalComplement ∧ interpret recovered = actualRecovered := by
  constructor
  · intro h
    unfold rejoinOwner? at h
    split at h
    next hEq =>
      have hOwn : originalComplement = recovered := Option.some.inj h
      subst hOwn
      exact ⟨rfl, hEq.symm⟩
    next => contradiction
  · rintro ⟨rfl, hEq⟩
    simp [rejoinOwner?, hEq]

theorem rejoinOwner?_changed_refused {Owner PortView : Type} [DecidableEq PortView]
    (interpret : Owner → PortView) (originalComplement : Owner)
    (actualRecovered : PortView) (hChanged : actualRecovered ≠ interpret originalComplement) :
    rejoinOwner? interpret originalComplement actualRecovered = none := by
  simp [rejoinOwner?, hChanged]

/-- Carrier-neutral four-way decomposition of transduction Gate A:
    (1) `returnCoherent` across objects (`k=0`), relations (`k=1`), and equations (`k=2`),
    (2) `factorRealized` (forward step obeys the claimed factor law under held complement),
    (3) `measuredReach` (`D_d ∘ K_η ∘ N_θ ≃ id` on target subset),
    (4) `carrierUsable` (surface well-formedness, non-semantic). -/
structure ReturnCoherenceGate where
  returnCoherent_k0 : Bool
  returnCoherent_k1 : Bool
  returnCoherent_k2 : Bool
  factorRealized    : Bool
  measuredReach     : Bool
  carrierUsable     : Bool
  deriving DecidableEq, Repr

def ReturnCoherenceGate.certifiedSemantic (g : ReturnCoherenceGate) : Bool :=
  g.returnCoherent_k0 && g.returnCoherent_k1 && g.returnCoherent_k2 &&
  g.factorRealized && g.measuredReach

/-- **Why Inverse Erasure Alone Does Not Prove Factor Realization:**
    An identity/noop forward transform followed by view erasure trivially satisfies
    `returnCoherent_k0..k2 = true`, yet fails `factorRealized` when the claimed factor
    was never varied under held complement (`certifiedSemantic = false`). -/
theorem erasure_alone_insufficient_for_factor_realization :
    let g : ReturnCoherenceGate := ⟨true, true, true, false, true, true⟩
    (g.returnCoherent_k0 && g.returnCoherent_k1 && g.returnCoherent_k2) = true ∧
    g.certifiedSemantic = false := by
  decide

/-! ## 7. Cross-Epoch Discrete–Embodied Stratified Port Weaves (`Epoch I ↔ Epoch II`)

Embodied Epoch-II components (`transduce` pre-paid cone transitions, `flux` net currents,
`saddle` 4-clause territory-guarded coalitions) are NOT monotone in incoming port atoms:
adding an extra cost-bearing trigger or cross-territory write can flip feasibility from
`true` to `false`. Consequently, cross-epoch port edges into embodied components carry
`negative := true` in `WeaveEdge` and evaluate deterministically via bottom-up stratification. -/

/-- Witness that embodied coalition/resource port evaluation is non-monotone in incoming atoms:
    activating a single competent, territory-safe action succeeds (`true`), whereas adding a
    second cost-bearing or cross-territory-clobbering trigger on top of it fails (`false`). -/
def embodiedPortStepBool (act1Active act2ClobberActive : Bool) (budget cost1 cost2 : Nat) : Bool :=
  let totalCost := (if act1Active then cost1 else 0) + (if act2ClobberActive then cost2 else 0)
  act1Active && (!act2ClobberActive) && decide (totalCost ≤ budget)

theorem embodied_port_nonmonotone_witness :
    embodiedPortStepBool true false 5 3 4 = true ∧
    embodiedPortStepBool true true  5 3 4 = false := by
  decide

/-- Two-stage cross-epoch stratified evaluation: a monotone deductive component `F_ded`
    settles at stratum `0` to `S_ded`, which then feeds a deterministic embodied Epoch-II
    evaluator `evalEmbodied : (U → Prop) → Verdict` at stratum `1` (`σ_ded = 0 < 1 = σ_emb`).
    Because `F_ded` is permutation- and fixed-point-unique on stratum `0`, the downstream
    embodied verdict is uniquely determined. -/
theorem validCrossEpochTwoStage :
    ValidWeaveStratification
      ([⟨(0 : Fin 2), ⟨1, by decide⟩, true⟩] : List (WeaveEdge (Fin 2)))
      (fun i => i.val) := by
  intro e he
  rcases List.mem_singleton.mp he with rfl
  decide

theorem cross_epoch_stratified_unique {U Verdict : Type}
    (evalEmbodied : (U → Prop) → Verdict)
    {S₁ S₂ : U → Prop} (hSettledEq : ∀ x, S₁ x ↔ S₂ x) :
    evalEmbodied S₁ = evalEmbodied S₂ := by
  have hFun : S₁ = S₂ := funext (fun x => propext (hSettledEq x))
  rw [hFun]

end QSD.Weave
