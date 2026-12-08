/-
Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
Licensed under CC-BY-4.0 (no patent license granted); see ../../LICENSE.

Quantitative Symbolic Dynamics (QSD) — Epoch-I Operator Laws & Relative Completeness.
Machine-checked universal definitions and theorems for all fourteen Epoch-I operators
(`Cl`, `neg`, `inv`, `nf`, `pi`, `match`, `compare`, `disj`, `sat`, `addr`, `pol`,
`sup`, `exists`, `rho`), `CompletenessRelativeToClass` instantiated on an explicit
impostor family, and the two programme meta-laws (`transfer_separation`,
`build_readout_separation`).
-/

import QSD.Carriers

namespace QSD.EpochI

open QSD

/-! ## 1. `Cl` — Abstract Closure & Finite-Step Horn Rule Closure -/

structure ClosureOperator (α : Type) where
  cl         : (α → Prop) → (α → Prop)
  extensive  : ∀ S x, S x → cl S x
  monotone   : ∀ S T, (∀ x, S x → T x) → ∀ x, cl S x → cl T x
  idempotent : ∀ S x, cl (cl S) x ↔ cl S x

/-- Closure-inert context invariance: adding facts already inside `cl S` leaves `cl` unchanged. -/
theorem cl_inert_context_invariance {α : Type} (C : ClosureOperator α)
    (S Δ : α → Prop) (hInert : ∀ x, Δ x → C.cl S x) :
    ∀ x, C.cl (fun y => S y ∨ Δ y) x ↔ C.cl S x := by
  intro x
  constructor
  · intro h
    have hSub : ∀ y, (S y ∨ Δ y) → C.cl S y := by
      intro y hy
      cases hy with
      | inl hs => exact C.extensive S y hs
      | inr hd => exact hInert y hd
    exact (C.idempotent S x).mp (C.monotone (fun y => S y ∨ Δ y) (C.cl S) hSub x h)
  · intro h
    exact C.monotone S (fun y => S y ∨ Δ y) (fun _ hy => Or.inl hy) x h

/-- Ground definite rule `premises ⊢ conclusion` over typed ground atoms `AtomT`. -/
structure GroundRule (AtomT : Type) where
  premises   : List AtomT
  conclusion : AtomT
  deriving DecidableEq, Repr

/-- Single forward-chaining deduction step over a boolean fact valuation `S`. -/
def applyRulesStep {AtomT : Type} [DecidableEq AtomT]
    (S : AtomT → Bool) (rules : List (GroundRule AtomT)) : AtomT → Bool :=
  fun a => S a || rules.any (fun r => r.premises.all S && decide (r.conclusion = a))

/-- `k`-step iterated forward-chaining rule closure. -/
def iterRuleClosure {AtomT : Type} [DecidableEq AtomT] :
    Nat → (AtomT → Bool) → List (GroundRule AtomT) → (AtomT → Bool)
  | 0, S, _     => S
  | k + 1, S, R => iterRuleClosure k (applyRulesStep S R) R

theorem applyRulesStep_extensive {AtomT : Type} [DecidableEq AtomT]
    (S : AtomT → Bool) (R : List (GroundRule AtomT)) (a : AtomT)
    (h : S a = true) : applyRulesStep S R a = true := by
  simp [applyRulesStep, h]

theorem iterRuleClosure_extensive {AtomT : Type} [DecidableEq AtomT]
    (k : Nat) (S : AtomT → Bool) (R : List (GroundRule AtomT)) (a : AtomT)
    (h : S a = true) : iterRuleClosure k S R a = true := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih => exact ih (applyRulesStep S R) (applyRulesStep_extensive S R a h)

private theorem list_all_mono {α : Type} {p q : α → Bool}
    (hpq : ∀ x, p x = true → q x = true) :
    ∀ (xs : List α), xs.all p = true → xs.all q = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨hpq x h.1, list_all_mono hpq xs h.2⟩

private theorem list_any_mono {α : Type} {p q : α → Bool}
    (hpq : ∀ x, p x = true → q x = true) :
    ∀ (xs : List α), xs.any p = true → xs.any q = true
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h ⊢
    cases h with
    | inl hx => exact Or.inl (hpq x hx)
    | inr hxs => exact Or.inr (list_any_mono hpq xs hxs)

theorem applyRulesStep_monotone {AtomT : Type} [DecidableEq AtomT]
    {S₁ S₂ : AtomT → Bool} (hSub : ∀ x, S₁ x = true → S₂ x = true)
    (R : List (GroundRule AtomT)) (a : AtomT) :
    applyRulesStep S₁ R a = true → applyRulesStep S₂ R a = true := by
  unfold applyRulesStep
  simp only [Bool.or_eq_true]
  intro h
  cases h with
  | inl hs => exact Or.inl (hSub a hs)
  | inr hr =>
    refine Or.inr (list_any_mono (fun r hprem => ?_) R hr)
    simp only [Bool.and_eq_true] at hprem ⊢
    exact ⟨list_all_mono hSub r.premises hprem.1, hprem.2⟩

theorem iterRuleClosure_monotone {AtomT : Type} [DecidableEq AtomT]
    (k : Nat) {S₁ S₂ : AtomT → Bool} (hSub : ∀ x, S₁ x = true → S₂ x = true)
    (R : List (GroundRule AtomT)) (a : AtomT) :
    iterRuleClosure k S₁ R a = true → iterRuleClosure k S₂ R a = true := by
  induction k generalizing S₁ S₂ with
  | zero => exact hSub a
  | succ k ih =>
    exact ih (fun x hx => applyRulesStep_monotone hSub R x hx)

theorem iterRuleClosure_fixpoint_idempotent {AtomT : Type} [DecidableEq AtomT]
    (k : Nat) (S : AtomT → Bool) (R : List (GroundRule AtomT))
    (hFix : applyRulesStep S R = S) :
    iterRuleClosure k S R = S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterRuleClosure, hFix, ih]

/-- Per-family associativity witness: partial binary tables need not be associative. -/
def nonAssocTable : Fin 3 → Fin 3 → Fin 3
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨2, by decide⟩
  | _, _           => ⟨0, by decide⟩

theorem partial_magma_not_universally_associative :
    ∃ a b c : Fin 3, nonAssocTable (nonAssocTable a b) c ≠ nonAssocTable a (nonAssocTable b c) := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ?_⟩
  decide

/-! ## 2. `neg` — Polarity Involution & Contrast -/

def flipPolarity : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

def negAtom {P E : Type} (a : Atom P E) : Atom P E :=
  { a with pol := flipPolarity a.pol }

theorem negAtom_involutive {P E : Type} (a : Atom P E) :
    negAtom (negAtom a) = a := by
  cases a with
  | mk p args pol => cases pol <;> rfl

theorem negAtom_ne_self {P E : Type} (a : Atom P E) :
    negAtom a ≠ a := by
  cases a with
  | mk p args pol =>
    cases pol <;> simp [negAtom, flipPolarity]

/-! ## 3. `inv` — Orientation Involution & Composition Anti-Automorphism -/

def invRel {α : Type} (R : Rel α) : Rel α :=
  fun x y => R y x

def compRel {α : Type} (R S : Rel α) : Rel α :=
  fun x z => ∃ y, R x y ∧ S y z

theorem invRel_involutive {α : Type} (R : Rel α) :
    invRel (invRel R) = R := rfl

theorem invRel_comp_anti_automorphism {α : Type} (R S : Rel α) (x z : α) :
    invRel (compRel R S) x z ↔ compRel (invRel S) (invRel R) x z := by
  constructor
  · rintro ⟨y, hry, hsz⟩; exact ⟨y, hsz, hry⟩
  · rintro ⟨y, hsz, hry⟩; exact ⟨y, hry, hsz⟩

/-! ## 4. `nf` — Equivalence-Partition Quotient Normal Form -/

/-- Canonical quotient normal form backed by an explicit equivalence relation `eqv`. -/
structure EquivPartition (α : Type) where
  eqv           : α → α → Prop
  refl          : ∀ x, eqv x x
  symm          : ∀ {x y}, eqv x y → eqv y x
  trans         : ∀ {x y z}, eqv x y → eqv y z → eqv x z
  nf            : α → α
  nf_in_class   : ∀ x, eqv x (nf x)
  eqv_iff_nf_eq : ∀ x y, eqv x y ↔ nf x = nf y

theorem nf_quotient_idempotent {α : Type} (P : EquivPartition α) (x : α) :
    P.nf (P.nf x) = P.nf x := by
  exact ((P.eqv_iff_nf_eq (P.nf x) x).mp (P.symm (P.nf_in_class x)))

theorem nf_merges_equivalent {α : Type} (P : EquivPartition α) {x y : α}
    (h : P.eqv x y) : P.nf x = P.nf y :=
  (P.eqv_iff_nf_eq x y).mp h

theorem nf_separates_inequivalent {α : Type} (P : EquivPartition α) {x y : α}
    (h : ¬P.eqv x y) : P.nf x ≠ P.nf y :=
  fun heq => h ((P.eqv_iff_nf_eq x y).mpr heq)

/-! ## 5. `pi` — Indexical Projection -/

def piProject {K V : Type} [DecidableEq K] (base state : K → V) (k : K) : K → V :=
  fun q => if q = k then state k else base q

theorem piProject_idempotent {K V : Type} [DecidableEq K] (base state : K → V) (k : K) :
    piProject base (piProject base state k) k = piProject base state k := by
  funext q
  by_cases h : q = k <;> simp [piProject, h]

theorem piProject_selects_coord {K V : Type} [DecidableEq K] (base state : K → V) (k : K) :
    piProject base state k k = state k := by
  simp [piProject]

theorem piProject_preserves_bystander {K V : Type} [DecidableEq K]
    (base state : K → V) {k q : K} (hne : q ≠ k) :
    piProject base state k q = base q := by
  simp [piProject, hne]

/-! ## 6. `match` — Polarity-Sensitive Atom Equivalence -/

def matchAtom {P E : Type} [DecidableEq P] [DecidableEq E] (a b : Atom P E) : Bool :=
  decide (a = b)

theorem matchAtom_refl {P E : Type} [DecidableEq P] [DecidableEq E] (a : Atom P E) :
    matchAtom a a = true := by
  simp [matchAtom]

theorem matchAtom_symm {P E : Type} [DecidableEq P] [DecidableEq E] (a b : Atom P E) :
    matchAtom a b = matchAtom b a := by
  by_cases h : a = b
  · subst h; rfl
  · have hba : b ≠ a := fun h' => h h'.symm
    simp [matchAtom, h, hba]

theorem matchAtom_trans {P E : Type} [DecidableEq P] [DecidableEq E] (a b c : Atom P E) :
    matchAtom a b = true → matchAtom b c = true → matchAtom a c = true := by
  simp [matchAtom]
  exact Eq.trans

theorem matchAtom_polarity_sensitive {P E : Type} [DecidableEq P] [DecidableEq E] (a : Atom P E) :
    matchAtom a (negAtom a) = false := by
  have hne : a ≠ negAtom a := fun h => negAtom_ne_self a h.symm
  simp [matchAtom, hne]

/-! ## 7. `compare` — Qualitative Strict Order & Exact Rational `QRat` Comparison -/

structure StrictOrder (α : Type) where
  gt     : α → α → Prop
  irrefl : ∀ x, ¬gt x x
  trans  : ∀ {x y z}, gt x y → gt y z → gt x z

theorem strictOrder_asymm {α : Type} (O : StrictOrder α) {x y : α} :
    O.gt x y → ¬O.gt y x :=
  fun hxy hyx => O.irrefl x (O.trans hxy hyx)

def compareQRatGe (lhs rhs : QRat) : Bool :=
  decide (rhs ≤ lhs)

theorem compareQRatGe_trans {x y z : QRat} :
    compareQRatGe x y = true → compareQRatGe y z = true → compareQRatGe x z = true := by
  simp only [compareQRatGe, decide_eq_true_eq]
  intro hxy hyz
  exact QRat.le_trans hyz hxy

theorem compareQRatGe_translation_invariant (x y c : QRat) :
    compareQRatGe (x + c) (y + c) = compareQRatGe x y := by
  by_cases h : y ≤ x
  · have hc : y + c ≤ x + c := (QRat.add_le_add_right y x c).mp h
    simp [compareQRatGe, h, hc]
  · have hc : ¬(y + c ≤ x + c) := fun h' => h ((QRat.add_le_add_right y x c).mpr h')
    simp [compareQRatGe, h, hc]

/-! ## 8. `disj` — Finite Branch Disjunction -/

structure Branch where
  eliminated : Bool
  licensed   : Bool
  deriving DecidableEq, Repr

def evalBranchDisj (branches : List Branch) : Bool :=
  branches.any (fun b => !b.eliminated && b.licensed)

theorem evalBranchDisj_iff_exists_live (branches : List Branch) :
    evalBranchDisj branches = true ↔ ∃ b ∈ branches, b.eliminated = false ∧ b.licensed = true := by
  simp [evalBranchDisj, List.any_eq_true]

theorem evalBranchDisj_eliminated_invariant (b : Branch) (branches : List Branch)
    (hElim : b.eliminated = true) :
    evalBranchDisj (b :: branches) = evalBranchDisj branches := by
  simp [evalBranchDisj, hElim]

/-! ## 9. `sat` — Finite Constraint Satisfaction (`feasible`, `may`, `must`, `count`) -/

def satFeasible {M : Type} (models : List M) (constraint : M → Bool) : Bool :=
  models.any constraint

def satMay {M : Type} (models : List M) (constraint query : M → Bool) : Bool :=
  models.any (fun m => constraint m && query m)

def satMust {M : Type} (models : List M) (constraint query : M → Bool) : Bool :=
  satFeasible models constraint && models.all (fun m => !constraint m || query m)

def satCount {M : Type} (models : List M) (constraint query : M → Bool) : Nat :=
  (models.filter (fun m => constraint m && query m)).length

theorem satMust_implies_satFeasible {M : Type} (models : List M) (C Q : M → Bool) :
    satMust models C Q = true → satFeasible models C = true := by
  unfold satMust
  simp only [Bool.and_eq_true]
  exact And.left

theorem satMust_implies_satMay {M : Type} (models : List M) (C Q : M → Bool) :
    satMust models C Q = true → satMay models C Q = true := by
  unfold satMust satFeasible satMay
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
  rintro ⟨⟨m, hmMem, hmC⟩, hAll⟩
  have hImp := hAll m hmMem
  simp [hmC] at hImp
  exact ⟨m, hmMem, hmC, hImp⟩

theorem satFeasible_iff_pos_count {M : Type} (models : List M) (C : M → Bool) :
    satFeasible models C = true ↔ 0 < satCount models C (fun _ => true) := by
  unfold satFeasible satCount
  simp only [Bool.and_true, List.any_eq_true, List.length_pos_iff_exists_mem, List.mem_filter]

/-! ## 10. `addr` — Row-Local Unique Argmax Address Selection over `QRat` -/

def isUniqueArgmax {n : Nat} (scores : Fin n → QRat) (winner : Fin n) : Prop :=
  ∀ j : Fin n, j ≠ winner → scores j < scores winner

theorem argmax_unique {n : Nat} {scores : Fin n → QRat} {i j : Fin n}
    (hi : isUniqueArgmax scores i) (hj : isUniqueArgmax scores j) : i = j :=
  Classical.byContradiction (fun hne => by
    have h1 : scores j < scores i := hi j (Ne.symm hne)
    have h2 : scores i < scores j := hj i hne
    have h3 : scores i < scores i := QRat.lt_trans h2 h1
    revert h3
    exact Quotient.inductionOn (scores i) (fun p hp => by
      change RawRat.ltProp p p at hp
      unfold RawRat.ltProp at hp
      omega))

theorem argmax_dominated_distractor_robust {n : Nat} {scores scores' : Fin n → QRat}
    {winner : Fin n} (hWin : isUniqueArgmax scores winner)
    (hSame : scores' winner = scores winner)
    (hDom : ∀ j : Fin n, j ≠ winner → scores' j < scores winner) :
    isUniqueArgmax scores' winner := by
  intro j hj
  have _ := hWin j hj
  rw [hSame]
  exact hDom j hj

/-! ## 11. `pol` — Output Policy Partition (`closedBinary` vs `openTernary`) -/

def applyPolicy (posHit negHit : Bool) (mode : PolicyMode) : Option PolicyLabel :=
  if posHit && negHit then none
  else match mode with
    | .closedBinary => some (if posHit then .trueLabel else .falseLabel)
    | .openTernary  => some (if posHit then .trueLabel else if negHit then .falseLabel else .unknownLabel)

theorem applyPolicy_consistent_total {posHit negHit : Bool} (mode : PolicyMode)
    (hCons : ¬(posHit = true ∧ negHit = true)) :
    (applyPolicy posHit negHit mode).isSome = true := by
  cases posHit <;> cases negHit <;> cases mode <;> simp [applyPolicy] at hCons ⊢

theorem applyPolicy_unproven_contrast :
    applyPolicy false false .closedBinary = some .falseLabel ∧
    applyPolicy false false .openTernary = some .unknownLabel ∧
    applyPolicy false false .closedBinary ≠ applyPolicy false false .openTernary := by
  decide

/-! ## 12. `sup` — Dung Argumentation Attack Graph, Defeat & Reinstatement -/

/-- Finite argumentation graph over vertex carrier `V`. -/
structure DungGraph (V : Type) where
  active  : V → Bool
  attacks : V → V → Bool

def activeAttackers {V : Type} (nodes : List V) (G : DungGraph V) (v : V) : List V :=
  nodes.filter (fun u => G.active u && G.attacks u v)

def acceptedRound1 {V : Type} (nodes : List V) (G : DungGraph V) (v : V) : Bool :=
  G.active v && (activeAttackers nodes G v).isEmpty

def defeatedRound1 {V : Type} (nodes : List V) (G : DungGraph V) (v : V) : Bool :=
  G.active v && (activeAttackers nodes G v).any (fun u => acceptedRound1 nodes G u)

def acceptedRound2 {V : Type} (nodes : List V) (G : DungGraph V) (v : V) : Bool :=
  G.active v && (activeAttackers nodes G v).all (fun u => defeatedRound1 nodes G u)

def evalDungSupport {V : Type} (nodes : List V) (G : DungGraph V) (v : V) : SupportState :=
  if !G.active v then .undecided
  else if acceptedRound2 nodes G v then .supported
  else if (activeAttackers nodes G v).any (fun u => acceptedRound2 nodes G u) then .undermined
  else .undecided

/-- Universal Unattacked Acceptance: any active node with no active attackers is `.supported`. -/
theorem dung_unattacked_supported {V : Type} (nodes : List V) (G : DungGraph V) (c : V)
    (hAct : G.active c = true)
    (hNoAtt : ∀ u ∈ nodes, G.active u = true → G.attacks u c = false) :
    evalDungSupport nodes G c = .supported := by
  have hEmpty : activeAttackers nodes G c = [] := by
    unfold activeAttackers
    rw [List.filter_eq_nil_iff]
    intro u hu
    by_cases hau : G.active u = true
    · simp [hau, hNoAtt u hu hau]
    · simp [hau]
  simp [evalDungSupport, acceptedRound2, hAct, hEmpty]

/-- Universal Non-Monotonic Attack Defeat (`SupportTransition = MOVE`):
    if `b ∈ nodes` is active and unattacked, and `b` attacks active `c` (with no active attacker
    of `c` defeated at round 1), then `c` evaluates to `.undermined`. -/
theorem dung_attack_undermines {V : Type} (nodes : List V) (G : DungGraph V) (b c : V)
    (hbMem : b ∈ nodes) (hbAct : G.active b = true) (hcAct : G.active c = true)
    (hbc : G.attacks b c = true)
    (hbUnatt : ∀ u ∈ nodes, G.active u = true → G.attacks u b = false) :
    evalDungSupport nodes G c = .undermined := by
  have hbEmpty : activeAttackers nodes G b = [] := by
    unfold activeAttackers
    rw [List.filter_eq_nil_iff]
    intro u hu
    by_cases hau : G.active u = true
    · simp [hau, hbUnatt u hu hau]
    · simp [hau]
  have hbDef1False : defeatedRound1 nodes G b = false := by
    simp [defeatedRound1, hbEmpty]
  have hbAcc2 : acceptedRound2 nodes G b = true := by
    simp [acceptedRound2, hbAct, hbEmpty]
  have hbInAttC : b ∈ activeAttackers nodes G c := by
    simp [activeAttackers, hbMem, hbAct, hbc]
  have hcNotAcc2 : acceptedRound2 nodes G c = false := by
    unfold acceptedRound2
    by_cases hAll : (activeAttackers nodes G c).all (fun u => defeatedRound1 nodes G u) = true
    · rw [List.all_eq_true] at hAll
      have hContr := hAll b hbInAttC
      rw [hbDef1False] at hContr
      nomatch hContr
    · simp [hAll]
  have hAnyAcc2 : (activeAttackers nodes G c).any (fun u => acceptedRound2 nodes G u) = true := by
    rw [List.any_eq_true]
    exact ⟨b, hbInAttC, hbAcc2⟩
  simp [evalDungSupport, hcAct, hcNotAcc2, hAnyAcc2]

/-- **Universal Dung Reinstatement Theorem (`sup`):**
    If `a ∈ nodes` is active and unattacked, `c` is active, and every active attacker `b` of `c`
    in `nodes` is attacked by `a`, then `a` defeats all attackers of `c` in Round 1 and
    reinstates `c` to `.supported` in Round 2. -/
theorem dung_reinstatement_universal {V : Type} (nodes : List V) (G : DungGraph V) (a c : V)
    (haMem : a ∈ nodes) (haAct : G.active a = true) (hcAct : G.active c = true)
    (haUnatt : ∀ w ∈ nodes, G.active w = true → G.attacks w a = false)
    (hDefends : ∀ b ∈ nodes, G.active b = true → G.attacks b c = true → G.attacks a b = true) :
    evalDungSupport nodes G c = .supported := by
  have haEmpty : activeAttackers nodes G a = [] := by
    unfold activeAttackers
    rw [List.filter_eq_nil_iff]
    intro w hw
    by_cases haw : G.active w = true
    · simp [haw, haUnatt w hw haw]
    · simp [haw]
  have haAcc1 : acceptedRound1 nodes G a = true := by
    simp [acceptedRound1, haAct, haEmpty]
  have hcAcc2 : acceptedRound2 nodes G c = true := by
    unfold acceptedRound2
    simp only [hcAct, Bool.true_and, List.all_eq_true]
    intro b hbIn
    simp only [activeAttackers, List.mem_filter, Bool.and_eq_true] at hbIn
    obtain ⟨hbMem, hbAct, hbc⟩ := hbIn
    have hab : G.attacks a b = true := hDefends b hbMem hbAct hbc
    unfold defeatedRound1
    simp only [hbAct, Bool.true_and, List.any_eq_true]
    refine ⟨a, ?_, haAcc1⟩
    simp [activeAttackers, haMem, haAct, hab]
  simp [evalDungSupport, hcAct, hcAcc2]

/-! ## 13. `exists` — Scoped Witness Existence -/

def scopedExists {α : Type} [DecidableEq α] (scope witnesses : List α) : Bool :=
  scope.any (fun x => witnesses.contains x)

theorem scopedExists_iff_mem_inter {α : Type} [DecidableEq α] (scope witnesses : List α) :
    scopedExists scope witnesses = true ↔ ∃ x, x ∈ scope ∧ x ∈ witnesses := by
  simp [scopedExists, List.any_eq_true]

theorem scopedExists_mono_scope {α : Type} [DecidableEq α] {s₁ s₂ : List α} (w : List α)
    (hSub : ∀ x, x ∈ s₁ → x ∈ s₂) :
    scopedExists s₁ w = true → scopedExists s₂ w = true := by
  rw [scopedExists_iff_mem_inter, scopedExists_iff_mem_inter]
  rintro ⟨x, hx1, hxw⟩
  exact ⟨x, hSub x hx1, hxw⟩

/-! ## 14. `rho`, `CompletenessRelativeToClass`, and the Two Programme Meta-Laws -/

/-- `rho`: Non-computing injective readout expression (`build_readout_separation`). -/
def readoutExpress {G S : Type} (ρ : G → S) (g : G) : S := ρ g

theorem build_readout_faithful {G S : Type} (ρ : G → S)
    (hInj : ∀ x y, ρ x = ρ y → x = y) (g₁ g₂ : G) :
    readoutExpress ρ g₁ = readoutExpress ρ g₂ ↔ g₁ = g₂ :=
  ⟨hInj g₁ g₂, fun h => h ▸ rfl⟩

/-- Meta-Law 1 (`transfer_separation`): perfect within-region separation (`x < 0`) does not
    entail cross-region transfer (`x > 0`). -/
theorem transfer_separation_witness :
    ∃ (trueOp localShortcut : Int × Bool → Bool),
      (∀ b, localShortcut (-1, b) = trueOp (-1, b)) ∧
      (∃ b, localShortcut (1, b) ≠ trueOp (1, b)) := by
  refine ⟨(fun p => p.2), (fun p => if p.1 < 0 then p.2 else !p.2), ?_, ?_⟩
  · intro b; cases b <;> decide
  · refine ⟨true, ?_⟩; decide

/-- Impostors in `F` that pass every obligation in `O` (i.e. unseparated by `O`). -/
def unseparatedImpostors {Fn : Type} (O : List (Fn → Bool)) (F : List Fn) : List Fn :=
  F.filter (fun f => O.all (fun ob => ob f))

/-- An obligation set `O` is complete relative to impostor class `F` for true operator `fStar`
    when `fStar` satisfies every obligation in `O` and every impostor `f ∈ F` fails at least one. -/
def CompletenessRelativeToClass {Fn : Type}
    (O : List (Fn → Bool)) (fStar : Fn) (F : List Fn) : Prop :=
  (∀ ob ∈ O, ob fStar = true) ∧ (∀ f ∈ F, ∃ ob ∈ O, ob f = false)

/-- **Relative Completeness Characterization Theorem:**
    Assuming `fStar` satisfies all obligations in `O`, `O` separates `fStar` from every impostor
    in `F` if and only if the missing-separation residue `unseparatedImpostors O F` is empty. -/
theorem completenessRelativeToClass_iff_unseparated_nil {Fn : Type}
    (O : List (Fn → Bool)) (fStar : Fn) (F : List Fn)
    (hSound : ∀ ob ∈ O, ob fStar = true) :
    CompletenessRelativeToClass O fStar F ↔ unseparatedImpostors O F = [] := by
  unfold CompletenessRelativeToClass unseparatedImpostors
  rw [List.filter_eq_nil_iff]
  constructor
  · rintro ⟨_, hSep⟩ f hf
    obtain ⟨ob, hobMem, hobFalse⟩ := hSep f hf
    intro hAll
    rw [List.all_eq_true] at hAll
    have hTrue := hAll ob hobMem
    rw [hobFalse] at hTrue
    nomatch hTrue
  · intro hNil
    refine ⟨hSound, ?_⟩
    intro f hf
    have hNotAll := hNil f hf
    have hAllFalse : O.all (fun ob => ob f) = false :=
      Bool.eq_false_iff.mpr hNotAll
    rw [List.all_eq_false] at hAllFalse
    obtain ⟨ob, hobMem, hobNotTrue⟩ := hAllFalse
    exact ⟨ob, hobMem, Bool.eq_false_iff.mpr hobNotTrue⟩

/-- Concrete instantiation of `CompletenessRelativeToClass` over polarized support queries
    `(closureSupported : Bool, negatedQuery : Bool) → Bool`:
    - `truePolSupport (sup, neg) = xor sup neg`
    - Three distinct shortcuts: constant-`true`, polarity-blind (`sup`), and support-blind (`!neg`).
    Demonstrates both completeness of the 2-axis obligation set and necessity of each obligation. -/
def truePolSupport : Bool × Bool → Bool := fun p => xor p.1 p.2
def impConstTrue   : Bool × Bool → Bool := fun _ => true
def impPolBlind    : Bool × Bool → Bool := fun p => p.1
def impSupBlind    : Bool × Bool → Bool := fun p => !p.2

def obSupportContrast  : (Bool × Bool → Bool) → Bool :=
  fun f => decide (f (true, false) = true ∧ f (false, false) = false)

def obPolarityContrast : (Bool × Bool → Bool) → Bool :=
  fun f => decide (f (true, false) = true ∧ f (true, true) = false)

def polSupportImpostorFamily : List (Bool × Bool → Bool) :=
  [impConstTrue, impPolBlind, impSupBlind]

theorem concrete_impostor_family_separated_and_minimal :
    unseparatedImpostors [obSupportContrast, obPolarityContrast] polSupportImpostorFamily = [] ∧
    (unseparatedImpostors [obSupportContrast] polSupportImpostorFamily).length = 1 ∧
    (unseparatedImpostors [obPolarityContrast] polSupportImpostorFamily).length = 1 := by
  decide

/-! ## 16. Per-Family Witnessed `associativity` (`PartialMagma` Falsification vs. Order Monoid) -/

/-- A partial binary composition table over relation labels `R`: `Cl` closes over all
    admissible bracketings, whereas associativity `(x ∘ y) ∘ z = x ∘ (y ∘ z)` is a
    per-family witnessed property rather than an universal axiom. -/
inductive RelTag where
  | r1 | r2 | r3 | leftOut | rightOut
  deriving DecidableEq, Repr

/-- Explicit 5-tag partial relational magma where both bracketings `(r1 ∘ r2) ∘ r3` and
    `r1 ∘ (r2 ∘ r3)` are defined (`some`) yet evaluate to distinct tags (`leftOut ≠ rightOut`). -/
def witnessedPartialMagma : RelTag → RelTag → Option RelTag
  | .r1, .r2       => some .leftOut
  | .leftOut, .r3  => some .leftOut
  | .r2, .r3       => some .rightOut
  | .r1, .rightOut => some .rightOut
  | _, _           => none

theorem partial_magma_associativity_falsifiable :
    (witnessedPartialMagma .r1 .r2 >>= fun xy => witnessedPartialMagma xy .r3) = some .leftOut ∧
    (witnessedPartialMagma .r2 .r3 >>= fun yz => witnessedPartialMagma .r1 yz) = some .rightOut ∧
    (witnessedPartialMagma .r1 .r2 >>= fun xy => witnessedPartialMagma xy .r3) ≠
      (witnessedPartialMagma .r2 .r3 >>= fun yz => witnessedPartialMagma .r1 yz) := by
  decide

/-- By contrast, strict-order composition (`gt ∘ gt = gt`, `lt ∘ lt = lt`) is associative
    everywhere defined (`associativity` witnessed cleanly on the ordering family). -/
inductive StrictOrderRel where
  | gt | lt
  deriving DecidableEq, Repr

def composeStrictOrder : StrictOrderRel → StrictOrderRel → Option StrictOrderRel
  | .gt, .gt => some .gt
  | .lt, .lt => some .lt
  | _, _     => none

theorem strict_order_composition_associative (x y z : StrictOrderRel) :
    (composeStrictOrder x y >>= fun xy => composeStrictOrder xy z) =
    (composeStrictOrder y z >>= fun yz => composeStrictOrder x yz) := by
  cases x <;> cases y <;> cases z <;> decide

/-! ## 17. Partial Composition Inverse Action & 10-Element Relational Magma Witness -/

/-- Partial binary composition table without unit or associativity axioms. -/
structure PartialComposition (R : Type) where
  compose? : R → R → Option R

/-- Orientation inversion action over a partial composition table: involutive everywhere,
    and an anti-automorphism wherever both forward and reversed compositions are defined. -/
structure InverseActionOver {R : Type} (comp : PartialComposition R) where
  invert   : R → R
  involutive : ∀ r, invert (invert r) = r
  reversesDefinedComposition :
    ∀ a b ab rev,
      comp.compose? a b = some ab →
      comp.compose? (invert b) (invert a) = some rev →
      invert ab = rev

/-- Canonical 10-element domain-neutral relational magma (`RelMeta`):
    2 symmetric self-inverses (`partner`, `sibling`) and 4 asymmetric pairs (`child`/`invChild`,
    `grand`/`invGrand`, `affinal`/`invAffinal`, `collateral`/`invCollateral`). -/
inductive RelMeta where
  | child | invChild | partner | sibling | grand | invGrand
  | affinal | invAffinal | collateral | invCollateral
  deriving DecidableEq, Repr

namespace RelMeta

def compose? : RelMeta → RelMeta → Option RelMeta
  | .child, .child        => some .grand
  | .child, .partner      => some .affinal
  | .child, .sibling      => some .child
  | .child, .invCollateral => some .sibling
  | .child, .invGrand     => some .invChild
  | .invChild, .child     => some .sibling
  | .invChild, .invChild  => some .invGrand
  | .invChild, .sibling   => some .invCollateral
  | .partner, .invChild   => some .invAffinal
  | .partner, .grand      => some .grand
  | .partner, .child      => some .child
  | .sibling, .sibling    => some .sibling
  | .sibling, .invGrand   => some .invGrand
  | .sibling, .child      => some .collateral
  | .sibling, .invChild   => some .invChild
  | .grand, .sibling      => some .grand
  | _, _                  => none

def invert : RelMeta → RelMeta
  | .child         => .invChild
  | .invChild      => .child
  | .partner       => .partner
  | .sibling       => .sibling
  | .grand         => .invGrand
  | .invGrand      => .grand
  | .affinal       => .invAffinal
  | .invAffinal    => .affinal
  | .collateral    => .invCollateral
  | .invCollateral => .collateral

@[simp] theorem invert_involutive (r : RelMeta) : invert (invert r) = r := by
  cases r <;> rfl

theorem reverses_defined_composition :
    ∀ a b ab rev,
      compose? a b = some ab →
      compose? (invert b) (invert a) = some rev →
      invert ab = rev := by
  intro a b ab rev hF hB
  cases a <;> cases b <;> simp [compose?, invert] at hF hB
  all_goals subst ab <;> subst rev <;> rfl

def inverseAction : InverseActionOver ⟨compose?⟩ where
  invert := invert
  involutive := invert_involutive
  reversesDefinedComposition := reverses_defined_composition

/-- Exact 1-of-15 non-associative witness on the 10-element relational magma. -/
theorem canonical_nonassociative_triple :
    (compose? .partner .child >>= fun r => compose? r .invGrand) = some .invChild ∧
    (compose? .child .invGrand >>= fun r => compose? .partner r) = some .invAffinal := by
  decide

/-- Partiality asymmetry witness: `child ∘ invGrand` is defined while `grand ∘ invChild` is `none`,
    so graph closure completes the reverse edge via the `invert` step rather than reversed chains. -/
theorem canonical_partiality_asymmetry :
    compose? .child .invGrand = some .invChild ∧
    compose? (invert .invGrand) (invert .child) = none := by
  decide

end RelMeta

/-! ## 18. Strict-Order Closure Anti-Automorphism & 4-State Qualitative Morphism -/

/-- Inductive transitive derivability of strict order pairs `a > b`. -/
inductive OrderDerives {Item : Type} (pairs : List (Item × Item)) : Item → Item → Prop where
  | fact {a b : Item} (h : (a, b) ∈ pairs) : OrderDerives pairs a b
  | trans {a b c : Item} : OrderDerives pairs a b → OrderDerives pairs b c → OrderDerives pairs a c

theorem orderDerives_cut {Item : Type} {pairs derived : List (Item × Item)}
    (hG : ∀ p ∈ derived, OrderDerives pairs p.1 p.2)
    {a b : Item} (hD : OrderDerives derived a b) : OrderDerives pairs a b := by
  induction hD with
  | fact hm => exact hG _ hm
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

def invertOrderPairs {Item : Type} (pairs : List (Item × Item)) : List (Item × Item) :=
  pairs.map fun p => (p.2, p.1)

theorem invertOrderPairs_involutive {Item : Type} (pairs : List (Item × Item)) :
    invertOrderPairs (invertOrderPairs pairs) = pairs := by
  induction pairs with
  | nil => rfl
  | cons p ps ih => simp [invertOrderPairs] at ih ⊢; exact ih

/-- Closure-form anti-automorphism on strict orders: `Cl(inv(P)) = inv(Cl(P))`. -/
theorem orderDerives_invert_iff {Item : Type} {pairs : List (Item × Item)} {a b : Item} :
    OrderDerives (invertOrderPairs pairs) a b ↔ OrderDerives pairs b a := by
  have hMem : ∀ {x y : Item}, (x, y) ∈ invertOrderPairs pairs ↔ (y, x) ∈ pairs := by
    intro x y
    constructor
    · intro hm; rcases List.mem_map.mp hm with ⟨p, hp, heq⟩; cases heq; exact hp
    · intro hm; exact List.mem_map.mpr ⟨(y, x), hm, rfl⟩
  constructor
  · intro h; induction h with
    | fact hm => exact .fact (hMem.mp hm)
    | trans _ _ ih1 ih2 => exact .trans ih2 ih1
  · intro h; induction h with
    | fact hm => exact .fact (hMem.mpr hm)
    | trans _ _ ih1 ih2 => exact .trans ih2 ih1

/-- Four-state qualitative operand morphism separating `eq` from `distinctIncomparable`
    so reflexive Boolean queries (`ge`, `le`) factor cleanly without weakening irreflexive `gt`. -/
inductive QualitativeOperandState where
  | gt | lt | eq | distinctIncomparable
  deriving DecidableEq, Repr

inductive OrderQueryDirection where
  | gt | lt | ge | le
  deriving DecidableEq, Repr

def booleanOrderQueryTruth (state : QualitativeOperandState) (dir : OrderQueryDirection) : Bool :=
  match dir with
  | .gt => state == .gt
  | .lt => state == .lt
  | .ge => state == .gt || state == .eq
  | .le => state == .lt || state == .eq

theorem eq_satisfies_ge_and_le_not_strict :
    booleanOrderQueryTruth .eq .ge = true ∧
    booleanOrderQueryTruth .eq .le = true ∧
    booleanOrderQueryTruth .eq .gt = false ∧
    booleanOrderQueryTruth .eq .lt = false ∧
    booleanOrderQueryTruth .distinctIncomparable .ge = false := by
  decide

/-! ## 19. Synchronous Dung Grounded Least Fixed Point, `AttackEdit`, & `W1 ≡ W2` Overlap -/

/-- Characteristic defense operator `D_G(S)` over an arbitrary finite closed argument set `V`. -/
def dungDefended {V : Type} (args : List V) (attacks : V → V → Bool) (S : V → Prop) : V → Prop :=
  fun v => v ∈ args ∧ ∀ u ∈ args, attacks u v = true → ∃ w ∈ args, S w ∧ attacks w u = true

theorem dungDefended_monotone {V : Type} (args : List V) (attacks : V → V → Bool)
    {S T : V → Prop} (hST : ∀ x, S x → T x) :
    ∀ v, dungDefended args attacks S v → dungDefended args attacks T v := by
  intro v ⟨hv, hDef⟩
  refine ⟨hv, fun u hu huv => ?_⟩
  obtain ⟨w, hwMem, hwS, hwu⟩ := hDef u hu huv
  exact ⟨w, hwMem, hST w hwS, hwu⟩

/-- Canonical synchronous grounded iteration `S_0 = ∅`, `S_{k+1} = D_G(S_k)`. -/
def iterateDungDefended {V : Type} (args : List V) (attacks : V → V → Bool) : Nat → (V → Prop)
  | 0     => fun _ => False
  | k + 1 => dungDefended args attacks (iterateDungDefended args attacks k)

theorem iterateDungDefended_mono_step {V : Type} (args : List V) (attacks : V → V → Bool) :
    ∀ k v, iterateDungDefended args attacks k v → iterateDungDefended args attacks (k + 1) v := by
  intro k
  induction k with
  | zero => intro _ h; exact h.elim
  | succ k ih => exact dungDefended_monotone args attacks (ih ·)

theorem iterateDungDefended_mono {V : Type} (args : List V) (attacks : V → V → Bool)
    {j k : Nat} (hjk : j ≤ k) :
    ∀ v, iterateDungDefended args attacks j v → iterateDungDefended args attacks k v := by
  induction hjk with
  | refl => intro _ h; exact h
  | step _ ih => intro v h; exact iterateDungDefended_mono_step args attacks _ v (ih v h)

/-- **Knaster–Tarski Leastness of Grounded Extension:**
    Every synchronous stage `S_k` is contained in every fixed point `F` of `D_G`. -/
theorem dung_iterate_subset_of_fixedPoint {V : Type} (args : List V) (attacks : V → V → Bool)
    {F : V → Prop} (hFix : ∀ v, dungDefended args attacks F v → F v) (k : Nat) :
    ∀ v, iterateDungDefended args attacks k v → F v := by
  induction k with
  | zero => intro _ h; exact h.elim
  | succ k ih =>
      intro v hv
      exact hFix v (dungDefended_monotone args attacks ih v hv)

/-- Typed fixed-vertex attack-edge edit (`insertAttack` / `deleteAttack`) and its involution. -/
inductive AttackEditOp where
  | insertAttack | deleteAttack
  deriving DecidableEq, Repr

def AttackEditOp.inverse : AttackEditOp → AttackEditOp
  | .insertAttack => .deleteAttack
  | .deleteAttack => .insertAttack

structure AttackEdit (V : Type) where
  op     : AttackEditOp
  source : V
  target : V
  deriving DecidableEq, Repr

def AttackEdit.inverse {V : Type} (e : AttackEdit V) : AttackEdit V :=
  { e with op := e.op.inverse }

theorem AttackEdit.inverse_involutive {V : Type} (e : AttackEdit V) :
    e.inverse.inverse = e := by
  cases e with
  | mk op s t => cases op <;> rfl

/-- Stratified NAF (`W1`) perfect-model predicate on a strictly ranked acyclic attack graph:
    an argument `v ∈ args` is `w1In` iff no attacker `u ∈ args` (`rank u < rank v`) is `w1In`. -/
def w1StratifiedIn {V : Type} (args : List V) (attacks : V → V → Bool)
    (rank : V → Nat) (hDag : ∀ u v, u ∈ args → v ∈ args → attacks u v = true → rank u < rank v)
    (v : V) (_hv : v ∈ args) : Prop :=
  ∀ u (hu : u ∈ args), attacks u v = true →
    ¬ w1StratifiedIn args attacks rank hDag u hu
termination_by rank v
decreasing_by exact hDag u v hu _hv ‹attacks u v = true›

/-- **`W1 ≡ W2` Stratified Defeat Overlap Theorem:**
    On any finite locally stratifiable (strictly ranked acyclic) attack graph, synchronous
    Dung grounded evaluation (`W2`) stabilizes for every vertex `v ∈ args` by stage `rank v + 1`
    and agrees identically with the stratified NAF perfect model (`W1`):
    `iterateDungDefended args attacks k v ↔ w1StratifiedIn ... v hv` for all `k ≥ rank v + 1`. -/
theorem w1_iff_w2_grounded_on_stratified_dag {V : Type}
    (args : List V) (attacks : V → V → Bool) (rank : V → Nat)
    (hDag : ∀ u v, u ∈ args → v ∈ args → attacks u v = true → rank u < rank v) :
    ∀ n (v : V) (hv : v ∈ args), rank v ≤ n →
      ∀ k, n + 1 ≤ k →
        (iterateDungDefended args attacks k v ↔ w1StratifiedIn args attacks rank hDag v hv) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro v hv hrv k hk
      cases k with
      | zero => omega
      | succ m =>
          unfold iterateDungDefended dungDefended
          rw [w1StratifiedIn]
          constructor
          · rintro ⟨_, hDef⟩ u hu huv hWu
            have hru : rank u < rank v := hDag u v hu hv huv
            obtain ⟨w, hwMem, hwIter, hwu⟩ := hDef u hu huv
            have hrw : rank w < rank u := hDag w u hwMem hu hwu
            have hwBound : rank w + 1 ≤ m := by omega
            have hWw : w1StratifiedIn args attacks rank hDag w hwMem :=
              (ih (rank w) (by omega) w hwMem (Nat.le_refl _) m hwBound).mp hwIter
            rw [w1StratifiedIn] at hWu
            exact hWu w hwMem hwu hWw
          · intro hNoW1Att
            refine ⟨hv, fun u hu huv => ?_⟩
            have hru : rank u < rank v := hDag u v hu hv huv
            have hNotWu : ¬ w1StratifiedIn args attacks rank hDag u hu := hNoW1Att u hu huv
            have hDbl : ¬ (∀ w (hw : w ∈ args), attacks w u = true →
                ¬ w1StratifiedIn args attacks rank hDag w hw) := by
              rwa [w1StratifiedIn] at hNotWu
            have ⟨w, hwMem, hwu, hWw⟩ :
                ∃ w, ∃ (hw : w ∈ args), attacks w u = true ∧
                  w1StratifiedIn args attacks rank hDag w hw := by
              apply Classical.byContradiction
              intro hNo
              apply hDbl
              intro w hw hwu hWw
              exact hNo ⟨w, hw, hwu, hWw⟩
            have hrw : rank w < rank u := hDag w u hwMem hu hwu
            have hwBound : rank w + 1 ≤ m := by omega
            have hwIter : iterateDungDefended args attacks m w :=
              (ih (rank w) (by omega) w hwMem (Nat.le_refl _) m hwBound).mpr hWw
            exact ⟨w, hwMem, hwIter, hwu⟩

/-- Cyclic attack graphs violate `W1` local stratifiability (`NonStratifiableError`). -/
theorem no_rank_for_attack_cycle {V : Type} {args : List V} {attacks : V → V → Bool}
    {a b : V} (ha : a ∈ args) (hb : b ∈ args)
    (hab : attacks a b = true) (hba : attacks b a = true)
    (rank : V → Nat)
    (hDag : ∀ u v, u ∈ args → v ∈ args → attacks u v = true → rank u < rank v) : False := by
  have h1 := hDag a b ha hb hab
  have h2 := hDag b a hb ha hba
  omega

/-- Cycle Presence Does Not Force `undecided` in `W2`:
    a mutual 2-cycle `0 ↔ 1` where unattacked defender `2` attacks `1` resolves `0` to
    `supported` in 2 synchronous Dung rounds (`0 ∈ iterateDungDefended [0,1,2] ... 2`). -/
def extDefendedCycleAttacks : Fin 3 → Fin 3 → Bool
  | ⟨1, _⟩, ⟨0, _⟩ => true
  | ⟨0, _⟩, ⟨1, _⟩ => true
  | ⟨2, _⟩, ⟨1, _⟩ => true
  | _, _           => false

theorem externally_defeated_cycle_supported :
    let nodes : List (Fin 3) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
    iterateDungDefended nodes extDefendedCycleAttacks 2 ⟨0, by decide⟩ := by
  refine ⟨by decide, fun u hu huv => ?_⟩
  rcases List.mem_cons.mp hu with rfl | hu1
  · cases huv
  · rcases List.mem_cons.mp hu1 with rfl | hu2
    · refine ⟨⟨2, by decide⟩, by decide, ?_, by decide⟩
      refine ⟨by decide, fun w hw hwu => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw1
      · cases hwu
      · rcases List.mem_cons.mp hw1 with rfl | hw2
        · cases hwu
        · rcases List.mem_cons.mp hw2 with rfl | hw3
          · cases hwu
          · cases hw3
    · rcases List.mem_cons.mp hu2 with rfl | hu3
      · cases huv
      · cases hu3

/-! ## 12. Order-Independent Logical Derivation Depth (`GroundDerivesAtMost`)

Logical derivation depth counts proof-DAG height rather than sequential rule-sweep count. -/

inductive GroundDerives {α : Type} (rules : List (GroundRule α)) (seeds : α → Prop) :
    α → Prop where
  | seed {x : α} : seeds x → GroundDerives rules seeds x
  | step {r : GroundRule α} :
      r ∈ rules →
      (∀ p ∈ r.premises, GroundDerives rules seeds p) →
      GroundDerives rules seeds r.conclusion

inductive GroundDerivesAtMost {α : Type} (rules : List (GroundRule α)) (seeds : α → Prop) :
    Nat → α → Prop where
  | seed {x : α} : seeds x → GroundDerivesAtMost rules seeds 0 x
  | step {d : Nat} {r : GroundRule α} :
      r ∈ rules →
      (∀ p ∈ r.premises, GroundDerivesAtMost rules seeds d p) →
      GroundDerivesAtMost rules seeds (d + 1) r.conclusion
  | weaken {d : Nat} {x : α} :
      GroundDerivesAtMost rules seeds d x →
      GroundDerivesAtMost rules seeds (d + 1) x

theorem GroundDerivesAtMost.weaken_le {α : Type} {rules : List (GroundRule α)} {seeds : α → Prop}
    {d₁ d₂ : Nat} {x : α} (hd : GroundDerivesAtMost rules seeds d₁ x) (hle : d₁ ≤ d₂) :
    GroundDerivesAtMost rules seeds d₂ x := by
  induction hle with
  | refl => exact hd
  | step _ ih => exact .weaken ih

theorem GroundDerivesAtMost.sound {α : Type} {rules : List (GroundRule α)} {seeds : α → Prop}
    {d : Nat} {x : α} (hd : GroundDerivesAtMost rules seeds d x) :
    GroundDerives rules seeds x := by
  induction hd with
  | seed hs => exact .seed hs
  | step hr _ ih => exact .step hr ih
  | weaken _ ih => exact ih

private theorem finitePremises_commonDepth {α : Type} {rules : List (GroundRule α)} {seeds : α → Prop}
    (ps : List α) (hAll : ∀ p ∈ ps, ∃ d, GroundDerivesAtMost rules seeds d p) :
    ∃ d, ∀ p ∈ ps, GroundDerivesAtMost rules seeds d p := by
  induction ps with
  | nil => exact ⟨0, fun _ hp => nomatch hp⟩
  | cons hd tl ih =>
      obtain ⟨d₁, hd₁⟩ := hAll hd (by simp)
      obtain ⟨d₂, hd₂⟩ := ih (fun p hp => hAll p (by simp [hp]))
      refine ⟨Nat.max d₁ d₂, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | htl
      · exact hd₁.weaken_le (Nat.le_max_left d₁ d₂)
      · exact (hd₂ p htl).weaken_le (Nat.le_max_right d₁ d₂)

theorem groundDerives_iff_exists_depth {α : Type} {rules : List (GroundRule α)} {seeds : α → Prop}
    {x : α} :
    GroundDerives rules seeds x ↔ ∃ d, GroundDerivesAtMost rules seeds d x := by
  constructor
  · intro h
    induction h with
    | seed hs => exact ⟨0, .seed hs⟩
    | step hr _ ih =>
        obtain ⟨d, hd⟩ := finitePremises_commonDepth _ ih
        exact ⟨d + 1, .step hr hd⟩
  · rintro ⟨_, hd⟩
    exact hd.sound

/-! ## 13. Antecedent-Footprint Specificity Defeat (`sup` Witness 3)

Strict antecedent-footprint inclusion `S₁ ⊃ S₂` forms a strict partial order
(irreflexive and transitive), allowing a strictly more specific derivation tree
(`a ∧ b → ¬q`) to override a general derivation (`a → +q`) without manually authored
external attack edges. -/

def subsetBool {α : Type} [DecidableEq α] (s₁ s₂ : List α) : Bool :=
  s₁.all (fun x => decide (x ∈ s₂))

def strictSupersetBool {α : Type} [DecidableEq α] (s₁ s₂ : List α) : Bool :=
  subsetBool s₂ s₁ && s₁.any (fun x => !decide (x ∈ s₂))

theorem strictSupersetBool_iff {α : Type} [DecidableEq α] (s₁ s₂ : List α) :
    strictSupersetBool s₁ s₂ = true ↔ (∀ x ∈ s₂, x ∈ s₁) ∧ (∃ x ∈ s₁, x ∉ s₂) := by
  simp [strictSupersetBool, subsetBool]

theorem strictSupersetBool_irrefl {α : Type} [DecidableEq α] (s : List α) :
    strictSupersetBool s s = false := by
  cases h : strictSupersetBool s s
  · rfl
  · rcases (strictSupersetBool_iff s s).mp h with ⟨_, x, hx, hnx⟩
    exact False.elim (hnx hx)

theorem strictSupersetBool_trans {α : Type} [DecidableEq α] {s₁ s₂ s₃ : List α}
    (h12 : strictSupersetBool s₁ s₂ = true) (h23 : strictSupersetBool s₂ s₃ = true) :
    strictSupersetBool s₁ s₃ = true := by
  rcases (strictSupersetBool_iff s₁ s₂).mp h12 with ⟨hsub12, x, hx1, hnx2⟩
  rcases (strictSupersetBool_iff s₂ s₃).mp h23 with ⟨hsub23, _⟩
  exact (strictSupersetBool_iff s₁ s₃).mpr
    ⟨fun z hz => hsub12 z (hsub23 z hz), x, hx1, fun hx3 => hnx2 (hsub23 x hx3)⟩

structure SignedDerivation (AtomId : Type) where
  footprint : List AtomId
  target    : AtomId
  polarity  : Polarity
  deriving DecidableEq, Repr

/-- Derivation `d₁` specificity-defeats `d₂` iff they conclude opposite polarities on the
    same target and `d₁`'s antecedent support footprint is a strict superset of `d₂`'s. -/
def specificityDefeats {AtomId : Type} [DecidableEq AtomId]
    (d₁ d₂ : SignedDerivation AtomId) : Bool :=
  decide (d₁.target = d₂.target) &&
  decide (d₁.polarity ≠ d₂.polarity) &&
  strictSupersetBool d₁.footprint d₂.footprint

def undefeatedDerivations {AtomId : Type} [DecidableEq AtomId]
    (ds : List (SignedDerivation AtomId)) : List (SignedDerivation AtomId) :=
  ds.filter (fun d => !ds.any (fun d' => specificityDefeats d' d))

/-- **Competing-Chain Specificity Override Witness:**
    General chain `[0] ⊢ +2` vs. specific joint chain `[0, 1] ⊢ -2` resolves uniquely to `-2`
    (`falseLabel`), whereas flipping the specific rule's polarity to `+2` resolves to `+2`
    (`trueLabel`) — proving answer-moving specificity contrast. -/
theorem competing_chain_specificity_override :
    let dGeneral : SignedDerivation Nat := ⟨[0], 2, .pos⟩
    let dSpecificNeg : SignedDerivation Nat := ⟨[0, 1], 2, .neg⟩
    let dSpecificPos : SignedDerivation Nat := ⟨[0, 1], 2, .pos⟩
    undefeatedDerivations [dGeneral, dSpecificNeg] = [dSpecificNeg] ∧
    (undefeatedDerivations [dGeneral, dSpecificPos]).all (fun d => d.polarity == .pos) = true := by
  decide

/-! ## 14. Classical Contrapositive (`Modus Tollens`) & Disjunctive Case-Splitting (`∨-Elim`) -/

structure SignedLit (V : Type) where
  var : V
  pol : Polarity
  deriving DecidableEq, Repr

def SignedLit.negate {V : Type} (l : SignedLit V) : SignedLit V :=
  ⟨l.var, flipPolarity l.pol⟩

def SignedLit.eval {V : Type} (val : V → Bool) (l : SignedLit V) : Bool :=
  match l.pol with
  | .pos => val l.var
  | .neg => !(val l.var)

theorem SignedLit.eval_negate {V : Type} (val : V → Bool) (l : SignedLit V) :
    l.negate.eval val = !(l.eval val) := by
  cases l with
  | mk v p => cases p <;> simp [SignedLit.negate, SignedLit.eval, flipPolarity]

/-- Soundness of classical contrapositive (`Modus Tollens`): `(p → q) ∧ ¬q ⊨ ¬p`. -/
theorem modusTollens_sound {V : Type} (val : V → Bool) (p q : SignedLit V)
    (hImp : p.eval val = true → q.eval val = true)
    (hNotQ : q.negate.eval val = true) :
    p.negate.eval val = true := by
  rw [SignedLit.eval_negate] at hNotQ ⊢
  cases hp : p.eval val
  · rfl
  · have hq : q.eval val = true := hImp hp
    rw [hq] at hNotQ
    cases hNotQ

/-- Soundness of binary disjunctive case-splitting (`∨-Elim`):
    `(a ∨ b) ∧ (a → c) ∧ (b → c) ⊨ c`. -/
theorem disjunctiveCaseSplit_sound {V : Type} (val : V → Bool) (a b c : SignedLit V)
    (hDisj : a.eval val = true ∨ b.eval val = true)
    (hAC : a.eval val = true → c.eval val = true)
    (hBC : b.eval val = true → c.eval val = true) :
    c.eval val = true := by
  rcases hDisj with ha | hb
  · exact hAC ha
  · exact hBC hb

/-! ## 15. Nested Finite-Domain Quantifier Alternation & Ground Equational Congruence -/

def evalForallExists {D : Type} (dom : List D) (R : D → D → Bool) : Bool :=
  dom.all (fun x => dom.any (fun y => R x y))

def evalExistsForall {D : Type} (dom : List D) (R : D → D → Bool) : Bool :=
  dom.any (fun y => dom.all (fun x => R x y))

/-- Universal quantifier-order implication: `∃ y ∈ D, ∀ x ∈ D, R x y ⟹ ∀ x ∈ D, ∃ y ∈ D, R x y`. -/
theorem existsForall_implies_forallExists {D : Type} (dom : List D) (R : D → D → Bool)
    (h : evalExistsForall dom R = true) :
    evalForallExists dom R = true := by
  simp only [evalExistsForall, List.any_eq_true, List.all_eq_true] at h
  rcases h with ⟨y, hyMem, hyAll⟩
  simp only [evalForallExists, List.all_eq_true, List.any_eq_true]
  intro x hxMem
  exact ⟨y, hyMem, hyAll x hxMem⟩

/-- Strict quantifier-alternation separation (`∀x ∃y R(x,y) ⇏ ∃y ∀x R(x,y)`):
    on `Fin 2` under diagonal equality `(x == y)`, `∀x ∃y` is `true` while `∃y ∀x` is `false`. -/
theorem forallExists_not_implies_existsForall :
    let dom : List (Fin 2) := [⟨0, by decide⟩, ⟨1, by decide⟩]
    let diag : Fin 2 → Fin 2 → Bool := fun x y => decide (x = y)
    evalForallExists dom diag = true ∧ evalExistsForall dom diag = false := by
  decide

/-- Ground equational terms (`const c` and unary/n-ary application `app f args`) and
    Birkhoff congruence soundness under any semantic carrier interpretation. -/
inductive GroundTerm (Sym : Type) (Const : Type) where
  | const (c : Const)
  | app1  (f : Sym) (arg : GroundTerm Sym Const)
  deriving DecidableEq, Repr

def GroundTerm.eval {Sym Const Carrier : Type}
    (iConst : Const → Carrier) (iSym : Sym → Carrier → Carrier) :
    GroundTerm Sym Const → Carrier
  | .const c => iConst c
  | .app1 f t => iSym f (t.eval iConst iSym)

inductive GroundEqDerives {Sym Const : Type}
    (axioms : GroundTerm Sym Const → GroundTerm Sym Const → Prop) :
    GroundTerm Sym Const → GroundTerm Sym Const → Prop where
  | ax {l r} : axioms l r → GroundEqDerives axioms l r
  | refl (t) : GroundEqDerives axioms t t
  | symm {l r} : GroundEqDerives axioms l r → GroundEqDerives axioms r l
  | trans {a b c} :
      GroundEqDerives axioms a b → GroundEqDerives axioms b c → GroundEqDerives axioms a c
  | cong1 (f : Sym) {a b} :
      GroundEqDerives axioms a b → GroundEqDerives axioms (.app1 f a) (.app1 f b)

/-- **Birkhoff Ground Equational Congruence Soundness**
    (including `f(a) = b ∧ g(b) = c ⊢ g(f(a)) = c`): -/
theorem GroundEqDerives.sound {Sym Const Carrier : Type}
    {axioms : GroundTerm Sym Const → GroundTerm Sym Const → Prop}
    (iConst : Const → Carrier) (iSym : Sym → Carrier → Carrier)
    (hModels : ∀ l r, axioms l r → l.eval iConst iSym = r.eval iConst iSym)
    {t₁ t₂ : GroundTerm Sym Const} (h : GroundEqDerives axioms t₁ t₂) :
    t₁.eval iConst iSym = t₂.eval iConst iSym := by
  induction h with
  | ax hax => exact hModels _ _ hax
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong1 f _ ih => exact congrArg (iSym f) ih

theorem ground_composition_chain {Sym Const : Type}
    {axioms : GroundTerm Sym Const → GroundTerm Sym Const → Prop}
    (f g : Sym) (a b c : Const)
    (h1 : axioms (.app1 f (.const a)) (.const b))
    (h2 : axioms (.app1 g (.const b)) (.const c)) :
    GroundEqDerives axioms (.app1 g (.app1 f (.const a))) (.const c) :=
  .trans (.cong1 g (.ax h1)) (.ax h2)

/-! ## 16. Context-Conditioned Contrast-Fiber Disposition (`operativeMove` vs. `lawRequiredHold`)

A contrast-axis flip on a product grid is NOT unconditionally `MOVE`: flipping `Polarity`
(`pos ↔ neg`) under `openTernary` is `MOVE` when `closureSupport = true` (`trueLabel ≠ falseLabel`)
and `lawRequiredHold` when `closureSupport = false` (`unknownLabel = unknownLabel`). -/

def evalSupportPolarityCell (closureSupport : Bool) (pol : Polarity) (mode : PolicyMode) :
    Option PolicyLabel :=
  match closureSupport, pol with
  | true, .pos  => applyPolicy true false mode
  | true, .neg  => applyPolicy false true mode
  | false, _    => applyPolicy false false mode

theorem polarity_flip_context_conditioned_disposition :
    evalSupportPolarityCell true .pos .openTernary ≠
      evalSupportPolarityCell true .neg .openTernary ∧
    evalSupportPolarityCell false .pos .openTernary =
      evalSupportPolarityCell false .neg .openTernary := by
  decide

/-! ## 17. Surjective `Facet ↠ Operator ↠ LawForm` Fiber Bundle

Operator symbols in `sorts.json` represent universal algebraic law-form groupings, while
`(operator, carrier, facet)` entries in `registry.py` inhabit the carrier-realization fibers
above each operator. Whenever every operator's declared law forms are witnessed in its
claim-bearing facet fiber and disjoint from falsified laws, the bundle is fiberwise complete
and consistent regardless of fiber cardinality asymmetry (`|π⁻¹(op)| ≥ 1`). -/

structure LawFormFiberBundle (Op LawF Facet : Type) where
  facetOp        : Facet → Op
  opRequiredLaws : Op → LawF → Bool
  facetWitnesses : Facet → LawF → Bool
  facetFalsifies : Facet → LawF → Bool
  fiberCoverage  : ∀ op lf, opRequiredLaws op lf = true →
                     ∃ f, facetOp f = op ∧ facetWitnesses f lf = true
  noFalsifiedReq : ∀ f lf, facetFalsifies f lf = true →
                     opRequiredLaws (facetOp f) lf = false

theorem LawFormFiberBundle.fiber_complete_and_consistent {Op LawF Facet : Type}
    (B : LawFormFiberBundle Op LawF Facet) (op : Op) (lf : LawF)
    (hReq : B.opRequiredLaws op lf = true) :
    ∃ f : Facet, B.facetOp f = op ∧ B.facetWitnesses f lf = true ∧ B.facetFalsifies f lf = false := by
  obtain ⟨f, hfOp, hfWit⟩ := B.fiberCoverage op lf hReq
  refine ⟨f, hfOp, hfWit, ?_⟩
  cases hFals : B.facetFalsifies f lf
  · rfl
  · have hContra := B.noFalsifiedReq f lf hFals
    rw [hfOp, hReq] at hContra
    cases hContra

end QSD.EpochI
