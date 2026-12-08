# The Operator Algebra of Quantitative Symbolic Dynamics

*Quantitative Symbolic Dynamics (`QSD`) specifies a typed, executable algebra of reasoning and collective-action operations and the laws by which they compose across logical, programmatic, multi-agent, and biophysical domains. This document defines the twenty-two typed carriers (`qsd/sorts.json`), the twenty-one operators (`54` `(operator, carrier, facet)` entries in `qsd/registry.py`: `53` claim-bearing realizations plus `1` non-claim-bearing `NAF/naive` audit baseline, verified by `verify_law_form_fiber_bundle()`), typed composition pipelines, `LawStatus` support strength and shortcut witnesses, constructive relative completeness (`55` single-operator obligations), and the two meta-laws (`transfer_separation`, `build_readout_separation`) separating internal state geometry from surface readout. Companion specifications: [OPERATOR_LATTICE.md](OPERATOR_LATTICE.md), [EXTENSION_CALCULUS.md](EXTENSION_CALCULUS.md), [WEAVE_ALGEBRA.md](WEAVE_ALGEBRA.md), and [TRANSDUCTION_AND_PEDAGOGY.md](TRANSDUCTION_AND_PEDAGOGY.md).*

---

## 1. Typed Carriers (`qsd/sorts.json#/$defs/value_type`)

Operators act over the closed set of twenty-two typed carriers defined in `qsd/sorts.json`:

- `entity` — an individual element of a finite or countable domain.
- `atom` — `predicate(args) ± neg`: a polarized relational or unary ground/pattern atom.
- `predicate` — a unary property or multi-place relational head symbol.
- `rule` — `premises ⊢ conclusion`: a definite or polarized Horn-style inference clause.
- `label` — a surface policy or readout string emitted after closure or state construction.
- `index` — a discrete position or row-local candidate slot identifier.
- `address` — a resolved structural reference or selected candidate slot address.
- `bool` — an exact two-valued truth verdict (`True` / `False`).
- `ordering` — a strict irreflexive, transitive binary order or comparison relation.
- `projection_key` — an indexical coordinate key selecting one state component.
- `branch` — a disjunctive alternative world or case carrying live/eliminated status.
- `set` — a finite collection of entities, atoms, witnesses, or relation pairs.
- `support_state` — three-valued defeasible argumentation status (`supported`, `undermined`, `undecided`).
- `quantity` — an exact rational scalar in `ℚ`.
- `constraint_model` — a finite variable-domain assignment or subset space with simultaneous constraints.
- `date` — a discrete temporal coordinate or ordered epoch value.
- `pointer_pair` — paired exact rational reader and writer channel matrices `(R, A)` in `ℚ^{n × k}`.
- `coupling_matrix` — an exact rational interaction, generator, or Markov operator `K` in `ℚ^{n × n}`.
- `resource_state` — a discrete atom set paired with a non-negative rational resource vector `r ∈ ℚ_{≥ 0}^m`.
- `path_current` — a directed non-negative edge transition flow `F` on a finite vertex graph.
- `game_tree` — a finite alternating game tree, zero-sum payoff matrix, observation quotient, or competence-mask coalition.
- `scale_morphism` — a rectangular surjection `Π ∈ ℚ^{m × n}`, right-inverse section `Λ ∈ ℚ^{n × m}` (`Π Λ = I_m`), and micro/macro operators `(Φ, Φ')`.

---

## 2. The Twenty-One Operators (`v13` Vocabulary, `54` Registered Facets)

Each operator name in `qsd/sorts.json` groups one or more typed `(operator, carrier, facet)` kernel realizations in `qsd/registry.py` sharing a governing algebraic law form (`53` claim-bearing integrated facets plus `1` `baseline_only` non-claim-bearing `NAF/naive` row).

### 2.1 Epoch I — Deductive, Relational, Non-Monotonic, Constraint, and Weave Operators (`14` Operators, `37` Facets)

1. **`Cl` — Closure (`(Atoms, Rules) → Atoms`; `10` facets).**
   *Law (`closure`; axis `closure_support`):* Spans monotone Horn least fixed point (`horn/least_fixed_point`, with deterministic minimal-DAG proof provenance `closure_with_provenance` and order-independent logical proof height `GroundDerivesAtMost`), locally stratified Negation-as-Failure (`NAF/stratified`, computing Przymusinski's order-independent perfect model via `closure_stratified` / `query_stratified` and rejecting ground negative cycles with `NonStratifiableError` and inconsistent closures with `ContradictionError`; contrasted against the `claim_bearing=False` rule-order-dependent `NAF/naive` baseline), classical contrapositive (`Modus Tollens`) and binary disjunctive case-splitting (`clause/modus_tollens_and_case_split` via `classical_clause_consequence`), partial-magma relational chain and graph closure (`relational/partial_magma_uniqueness`, `relational/graph_closure`, where `associativity` is falsified on `1/15` defined triples of `CANONICAL_RELATIONAL_SYSTEM` and per-instance soundness is restored by `is_strictly_unique`), associative strict-order closure (`ordering/transitive_closure`), and compound / cross-epoch weaves (`weave/dataflow_monotone_v0`, `weave/stratified_v1`, `weave/cross_epoch_embodied_v1`; see [WEAVE_ALGEBRA.md](WEAVE_ALGEBRA.md)).
2. **`neg` — Polarity Involution (`Atom → Atom`; `1` facet).**
   *Law (`involution`; axis `polarity`):* `neg(neg(a)) = a` and `neg(a) ≠ a`. Flipping consequent or query polarity is context-conditioned on product grids (`operative_MOVE` when `closure_support = present`, `law_required_HOLD` when `closure_support = absent` under `open_ternary`; `polarity_flip_context_conditioned_disposition` in `EpochI.lean`).
3. **`inv` — Orientation Inverse (`Rel → Rel`; `3` facets).**
   *Laws (`involution`, `anti_automorphism`; axis `inv_mode`):* `inv(inv(R)) = R` and `inv(R ∘ S) = inv(S) ∘ inv(R)` across binary relations (`invert_relation`), the 10-element relational magma (`total_inverse`, where `4` partiality asymmetries have `inv(a ∘ b)` defined while `inv(b) ∘ inv(a)` is undefined so graph closure completes reverse edges via the `inv` step), and strict orderings (`invert_order(Cl(P)) = Cl(invert_order(P))`).
4. **`nf` — Quotient Normal Form (`Set × Entity → Entity`; `1` facet).**
   *Law (`quotient`; axis `equivalence_status`):* Computes the reflexive, symmetric, transitive equivalence closure across input blocks and maps every element to the deterministic minimum representative of its merged equivalence component, guaranteeing `nf(nf(x)) = nf(x)` across overlapping blocks.
5. **`pi` — Indexical Projection (`(State, ProjectionKey) → State`; `2` facets).**
   *Law (`projection`; axis `projection_coord`):* Idempotent coordinate extraction `pi(pi(s, k), k) = pi(s, k)` preserving bystander defaults (`project`), plus register-keyed relational surface projection (`project_relation`).
6. **`match` — Polarity-Sensitive Atom Equality & Ground Congruence (`Atom × Atom → Bool`; `2` facets).**
   *Law (`equivalence`; axis `match_support`):* Reflexive, symmetric, and transitive equality on grounded polarized atoms (`match(a, neg(a)) = False`) and Birkhoff ground equational congruence closure (`term/ground_equational_congruence` via `ground_equational_congruence`, proving `f(a) = b ∧ g(b) = c ⊢ g(f(a)) = c`).
7. **`compare` — Qualitative & Quantitative Order Decision (`(Ordering | Quantity, Query) → Bool`; `4` facets).**
   *Law (`order_relation`; axes `carrier_kind`, `comparison_direction`, `comparison_threshold`):* Decides strict transitive DAG reachability (`gt` / `lt` / `unknown`, raising `InconsistentOrderError` on cycles), the 4-state qualitative operand morphism (`qualitative_operand_state`: `gt`, `lt`, `eq`, `distinct_incomparable` factoring `compare_order_boolean` across `gt/lt/ge/le`), and exact rational inequality (`compare_values`, `compare_named_quantity`) against peer items or fixed thresholds.
8. **`disj` — Finite Branch Disjunction (`Branch* → Bool`; `2` facets).**
   *Law (`disjunction`; axes `branch_cardinality`, `disjunct_role`):* Closed finite-branch disjunction (`branch_disj`, `disjunction_exists`) and row-local non-eliminated option resolution (`selected_option_live`, distinct from `addr` argmax).
9. **`sat` — Finite Constraint Satisfaction (`ConstraintModel → Bool | Quantity`; `3` facets).**
   *Law (`satisfaction`; axes `constraint_kind`, `query_modality`, `feasible_assignment_cardinality`, `feasible_assignment_space`):* Evaluates exact global satisfaction across general finite variable domains (`finite_sat`), injective ordered-slot schedule models (`schedule_satisfies`: `fixed_slot`, `not_slot`, `before`, `not_adjacent`, `exact_item_count`), and closed finite subset-selection models (`selection_satisfies`: `include`, `exclude`, `exact_size`, `selected_before`, `selected_adjacent`, `not_adjacent_selected`).
10. **`addr` — Row-Local Argmax Address (`(Index → Quantity) → Address`; `1` facet).**
    *Law (`argmax_selection`; axis `candidate_index`):* Unique row-local rational argmax selection (`CandidateCarrier.selectUniqueIndex?_eq_some_iff` in `Carriers.lean`), invariant to sub-maximal distractors and distinct from a fixed global slot shortcut.
11. **`pol` — Output Policy (`(Set, Atom) → Label`; `1` facet).**
    *Law (`policy_facet`; axis `policy_partition`):* Deterministic partition convention (`closed_binary` vs. `open_ternary`) over a consistent deductive closure (`law_required_HOLD` when truth is settled, `operative_MOVE` when unsettled).
12. **`sup` — Defeasible Support (`(SupportGraph, Entity) → SupportState`; `4` facets).**
    *Law (`non_monotonicity`; relation `SupportTransition`):* Spans active-subgraph grounded defeat & reinstatement (`defeasible_support`), synchronous Dung characteristic traces (`grounded_trace`: $S_0 = \emptyset, S_{i+1} = D_G(S_i)$ with involutive `AttackEdit` restoration certificates), the **`W1 ≡ W2` Stratified Overlap Equivalence** (`verify_w1_w2_overlap`, machine-proved as `w1_iff_w2_grounded_on_stratified_dag`), and strict antecedent-footprint specificity override (`specificity/antecedent_footprint_override` via `specificity_override_query`, where $S_1 \supsetneq S_2$ overrides a general derivation without external attack edges).
13. **`exists` — Scoped Witness Existence & Quantifier Alternation (`(Set, Set) → Bool`; `2` facets).**
    *Law (`existence`; axes `quantifier_scope`, `witness_cardinality`):* Scoped witness non-emptiness `Scope ∩ Witnesses ≠ ∅` (`scoped_exists`, `ExactFiniteSet` in `Carriers.lean`) and nested finite-domain quantifier alternation (`relation/quantifier_alternation` via `evaluate_quantifier_alternation`, proving `∃y ∀x R(x,y) ⟹ ∀x ∃y R(x,y)` with diagonal separation witness).
14. **`rho` — Readout Expression (`Entity → Label`; `1` facet).**
    *Law (`readout_expression`):* Injective non-computing readout homomorphism (`rho(g_1) = rho(g_2) ⇔ g_1 = g_2`), governed by `build_readout_separation`.

### 2.2 Epoch II — Embodied Pointer, Resource, Circulation, Saddle, and Coarse-Graining Operators (`7` Operators, `17` Facets)

15. **`cpl` — Bilinear Pointer Coupling & Chiral Ring Gate (`PointerPair → CouplingMatrix`; `3` facets).**
    *Law (`bilinear_coupling`; axes `channel_rank_feasibility`, `chiral_ring_regime`, `chimera_gauge_regime`, `chimera_symmetric_shift_regime`):* Maps `R, A ∈ ℚ^{n × k}` to `K = R A^T = S + N` with `S = (K + K^T)/2`, `N = (K - K^T)/2`, `Tr(S^T N) = 0`, channel-rank feasibility `rank(K) ≤ b` (allowing declared channels `k > b` when `rank(K) ≤ b`), and relative translation-free rank (`0` when `n = 1`).
    - *Universal Length-`n` Lagrange / Cauchy–Schwarz Saddle:* For `k = 1`, `K = r a^T` satisfies `((r · a)^2 - ‖r‖^2 ‖a‖^2)/4 = -(1/8) ∑_{i, j} (r_i a_j - r_j a_i)^2 ≤ 0` (`= 0` when `r, a` are collinear; strictly `< 0` whenever `r, a` are linearly independent).
    - *`GL_k(ℚ)` Monoculture Twin Invariance vs. Chimeric Quantifiers (`chimera_gauge_regime` & `chimera_symmetric_shift_regime`):* Under `G ∈ GL_k(ℚ)`, the contragredient twin `ũ = (G^T r, G^{-1} a)` preserves monoculture self-coupling `(G^T r)^T (G^{-1} a) = r^T a` for all `G` and all `(r, a)`. On mixed pairs `(u, ũ)`:
      - Antisymmetric chimeric skew `N_{u, ũ} = r^T (G^{-1} - G) a / 2` vanishes for all `(r, a) ∈ ℚ^k × ℚ^k` **if and only if `G = G^{-1}`** (`G^2 = I_k`, tested along `chimera_gauge_regime`);
      - Total chimeric cross-coupling `(K_{u, ũ}, K_{ũ, u})` matches `(K_{uu}, K_{uu})` for all `(r, a)` **if and only if `G = I_k`**. An involutive sign reversal such as `G = -I_k` (`u = (1, 1)` vs. `ũ = (-1, -1)`) has **zero** antisymmetric skew (`chimera_skew = 0`) yet flips symmetric cross-coupling from `+2` to `-2` (`chimera_symmetric_shift_regime`).
    - *Chiral Three-Node Hopf Gate:* On `J = -a I_3 - k C_3` (`a > 0, k ≥ 0`), synchronous mode `(1, 1, 1)^T` has eigenvalue `-(a + k) < 0`, while on `1^⊥` the characteristic roots have `Re(λ) = k/2 - a` and `Im(λ)^2 = (3/4) k^2`, crossing into endogenous oscillation iff `k > 2a` (and `Im(λ)^2 = 0` under symmetric coupling).
16. **`comm` — Non-Commutative Composition & Holonomy (`(CouplingMatrix, CouplingMatrix) → CouplingMatrix`; `2` facets).**
    *Law (`noncommutativity`; axis `composition_commutativity`):* Lie bracket `[A, B] = A B - B A` (skew-symmetry, Jacobi identity, similarity conjugation covariance `P [A, B] P^{-1} = [P A P^{-1}, P B P^{-1}]`), group commutator holonomy `A B A^{-1} B^{-1}`, loop resolvent `(I - G)^{-1}`, actor-matched brackets `[A^c, B^c]` vs. pooled `[Ā, B̄]`, and finite-map composition order sensitivity.
17. **`transduce` — Frame-Safe Pre-Paid Resource-Cone Transduction (`(ResourceState, Action) → ResourceState`; `1` facet).**
    *Law (`frame_conservation`; axis `cone_payment_feasibility`):* Updates `(S \ Del) ∪ Add` with `Del ⊆ Pre ⊆ S` and strict bystander conservation, gated by non-negative rational cone membership `r ∈ ℚ_{≥ 0}^m` and pre-paid solvency `r - c ≥ 0` **strictly prior** to crediting gain `g` (`r' = (r - c) + g`).
18. **`flux` — Path-Current Traffic & Kirchhoff–Hodge Decomposition (`PathCurrent → HodgeVerdict`; `1` facet).**
    *Law (`kirchhoff_hodge`; axis `path_current_regime`):* Strips zero-count transitions so zero-padded edges never alter graph support, splits active flows into symmetric traffic `T = (F + F^T)/2` and skew net current `J = F - F^T`, decomposes `J` orthogonally over `ℚ` into potential gradient and divergence-free cycle parts, and classifies flows into `rest`, `productive`, `regressive`, `reciprocal_churn` (`J = 0, T > 0`), `unproductive_transport` (acyclic nonzero `J^+`), and `cyclic_livelock` (directed cycle in strictly positive net current `J^+ > 0`).
19. **`quad` — Midpoint-Preserving Pairwise Quadratic Form (`(PointerPair, CouplingMatrix) → Quantity`; `1` facet).**
    *Law (`quadratic_form`; axis `hessian_pair_polarity`):* Evaluates `Q = D^T H(M) D = ⟨vech(H(M)), sym2(D)⟩` for symmetric `H = H^T`, midpoint `M = (x_i + x_j)/2`, difference `D = x_i - x_j`, and off-diagonal weight `2` in `sym2(D)`, separating `assortative` (`Q < 0`), `neutral` (`Q = 0`), and `disassortative` (`Q > 0`) pairs at matched first moment `M`.
20. **`saddle` — Minimax Duality, Todorov Desirability & Territory-Guarded `OR` Rescue (`GameTree → Verdict`; `5` facets).**
    *Laws (`minimax_duality`, `coalition_obstruction`; axes `equilibrium_regime`, `guarded_or_rescue_regime`, `team_bellman_regime`):* Exact tree minimax / alpha-beta invariance, von Neumann zero-sum simplex equilibrium, pure and mixed `observation_maximin`, Todorov linear desirability superposition `(I - Γ_I P_{II}) z_I = Γ_I P_{IB} z_B` (under M-matrix spectral solvability `ρ(Γ_I P_{II}) < 1`) vs. partner-perturbed team Bellman defect, and **Borromean meet-deadlock** rescued iff all four territory-guarded complementation clauses hold over `B` bits:
    1. Competent writes: `writes[a] ⊆ masks[a]`;
    2. Self-protected writes: `writes[a] ⊆ protected[a]`;
    3. Cross-actor leak-freedom: `writes[a] ∩ protected[b] = ∅` for all `a ≠ b`;
    4. Active competent guarded coverage: `⋃_a (writes[a] ∩ protected[a] ∩ masks[a]) = {0, …, B - 1}`.
21. **`cgr` — Multiscale Coarse-Graining, Intertwiner Defect & Approximate Lumpability (`ScaleMorphism → DefectDecomposition`; `4` facets).**
    *Law (`intertwining_lumpability`; axes `fibre_dispersion_regime`, `macro_bias_regime`, `covariance_clumping_regime`):* Splits rectangular `D = Π Φ - Φ' Π` (`Π Λ = I_m`) into right-factored macro bias `(Π Φ Λ - Φ') Π` plus intra-fibre dispersion `Π Φ (I_n - Λ Π)` (with exact Pythagorean Frobenius additivity `‖D‖_F^2 = ‖bias‖_F^2 + ‖dispersion‖_F^2` under the Moore–Penrose section `Λ = Π^T (Π Π^T)^{-1}`), completes non-lumpable linear projections via rational Krylov subspace iteration (`complete_lumpable_projection`), telescopes defects across `m` stages (`D_{0→m} = ∑_s Π_{s+1→m} D_{s→s+1} Π_{0→s}`), proves linear-in-horizon `ℓ_∞` error propagation `‖Π Φ^T - (Φ')^T Π‖_∞ ≤ T ε` for non-expansive dynamics (`cgr_approximate_lumpability_linear_bound` in `EpochII.lean`, `approximate_lumpability_horizon_bound` & `certify_perturbation_margin` in `qsd/pointer_action.py`), computes coarsest discrete lumpable refinements, and isolates ensemble covariance clumping `E[x^T M x] - μ^T M μ = Tr(M Σ)`.

---

## 3. Composition Pipelines & Rung Discernment

Operators compose along typed carrier boundaries so internal state transformation is never conflated with decision selection or surface expression:

```text
Symbolic Pipeline (Epoch I):
  (Atoms, Rules) ──Cl/nf/inv──▶ Closed Relational State ──match/compare/sat/sup──▶ Verdict ──pol──▶ Policy ──rho──▶ Label

Embodied Pipeline (Epoch II):
  PointerPairs ──cpl──▶ K = S + N ──comm/transduce/flux──▶ Feasible Trajectory ──quad/saddle──▶ Rescue / Equilibrium ──cgr──▶ Macro State + Defect
```

**Rung Discernment Discipline:** Declaring an additional operator on a composed pipeline (`rung`) is meaningful only if the evaluation suite includes both:
1. A **positive contrast** where all lower-rung inputs are held fixed in structure and toggling the new operator's registered axis flips the exact output; and
2. A **same-answer invariance** where varying a presentation or gauge degree of freedom to which the operator is algebraically blind leaves the output unchanged.

Without both witnesses, a complex multi-operator pipeline can be passed by a lower-rung heuristic that ignores the added stage.

---

## 4. Support Strength (`LawStatus`) & Characteristic Shortcut Signatures

Every `(operator, carrier, facet)` entry in `qsd/registry.py` grades each governing law clause with an explicit `support_strength` (`conjectural`, `single_instance`, `multi_instance`, `cross_family`, or `falsified`), validated by `qsd.validate_registry()`. Recording `falsified` per-family hypotheses (such as `associativity` on general binary relational tables) prevents silent over-generalization from well-behaved special cases (such as strict orderings).

| Operator / Scope | Plausible Shortcut or Defect | Separating Witness in `QSD` |
| :--- | :--- | :--- |
| `(Cl, neg)` | Echoing query polarity or counting negation tokens without running closure | `2 × 2` `(closure_support × polarity)` grid: agrees on `3/4` corners (`75%`), refuted at the `closure_support_absent` corner |
| `nf` | Single-pass block lookup without transitive component merging | Overlapping equivalence blocks `(a, b), (b, c), (d, e), (c, d)` where `nf(nf(x)) = nf(x)` fails without full union-find closure |
| `cpl` (chimera) | Checking only antisymmetric chasing `chimera_skew ≠ 0` | Involutive twin `G = -I` (`(1, 1)` vs. `(-1, -1)`): `chimera_skew = 0`, yet symmetric cross-coupling reverses `+2 → -2` (`chimera_symmetric_shift_regime`) |
| `transduce` | Checking end-of-step budget `r - c + g ≥ 0` | Action with `r = (1,)`, `c = (2,)`, `g = (5,)`: solvent after gain, insolvent before payment (`r - c < 0` refused) |
| `flux` | Computing cycle dimension `|E| - |V| + C` on raw edge dicts or undirected chords | Zero-count edge `("w", "u"): 0` or reciprocal chord `J_{uw} = 0` over an open DAG (`unproductive_transport`, not `cyclic_livelock`) |
| `saddle` (coalition) | Checking pooled competence `⋃ m_a = U` + disjoint writes `w_a ∩ w_b = ∅` | Reassigning Borromean tasks `(0b1011, 0b1100, 0b0110)` to incapable agents `(0b0100, 0b0010, 0b1001)`: disjoint, yet `w_a ⊈ m_a` (`rescued = False`) |
| `cgr` | Re-fitting macro operator `Φ'` when microfibers disperse, or substituting `μ^T M μ` for `E[x^T M x]` | `defect_decomposition` isolates `Π Φ (I - Λ Π) ≠ 0` requiring state-space extension (`complete_lumpable_projection`), while `clumping_covariance` isolates `Tr(M Σ)` |

---

## 5. The Completeness Invariant — Deriver-Not-Checker & Explicit Scope

In `QSD`, obligation grids are **derived ahead of evaluation** from the declared operator tuple (`derive_grid`, `derive_invariance_obligations`, `derive_relation_obligations`), never reverse-engineered post hoc from a candidate's errors.

Completeness of that derived obligation list is formalized **relative to an explicit impostor class** (`CompletenessRelativeToClass` in `lean/QSD/EpochI.lean` and `verify_registry_necessity_and_impostor_separation()` in `qsd/cells.py`):

- **Definition (`CompletenessRelativeToClass`):** Given true operator `O` and impostor family `𝓕`, obligation set `𝓞` is complete relative to `𝓕` iff `O` satisfies every `ω ∈ 𝓞` and `{Õ ∈ 𝓕 | ∀ ω ∈ 𝓞, ω(Õ) = True} = ∅`.
- **Constructive Single-Obligation Necessity (`21/21` Operators, `55/55` Obligations):** Across every operator (`33` `ContrastAxis` entries, `21` `InvarianceObligation` entries, and `1` `RelationObligation` entry), `verify_registry_necessity_and_impostor_separation()` constructs an executable impostor `Õ ≠ O` that passes 100% of remaining single-operator obligations when that single obligation is omitted and is refuted immediately when retained.
- **What Single-Obligation Completeness Does *Not* Claim (Three Explicit Boundaries):**
  1. *Multi-axis parity / XOR shortcuts:* Functions that match `O` along isolated 1D marginals while flipping joint corners lie outside single-axis checks and require evaluating the full Cartesian product grid `derive_grid(ops, depth_min, depth_max)`.
  2. *Multi-clause internal interactions:* Operators governed by simultaneous conjunctions (such as the four clauses of `guarded_or_rescue`) require explicit per-clause witness tests (`tests/test_qsd_formalism.py`) alongside registry-level axis checks.
  3. *Empirical sufficiency on continuous noisy substrates:* Lean 4 and exact-`ℚ` proofs certify that the algebraic laws and obligation grids are internally exact and non-redundant relative to `𝓕_reg`; whether additional physical or biological failure modes arise under noise, spatial aliasing, or unmodeled degrees of freedom is an empirical question for dynamical experiment.

---

## 6. The Two Meta-Laws & The `2 × 2` Repair Calculus

### 6.1 `transfer_separation` — Within-Region Decodability Is Not Operator Acquisition

High linear or functional separability of an operator's output within a single training or calibration region (`within_region_decodability`) does **not** entail unchanged transfer of that separator to a structurally disjoint region (`cross_region_transfer`):

```text
within_region_decodability(H) ⊬ cross_region_transfer(H)
```

Extraction without disjoint-support transfer diagnoses local memorization (`memorization_local_extraction`), never an acquired algebraic operator.

### 6.2 `build_readout_separation` — Geometry Computes, Readout Expresses

Operators are realized in internal state geometry; the readout `ρ` is an injective structure-preserving expression map (`rho(g_1) = rho(g_2) ⇔ g_1 = g_2`) and must never be trained to recompute a missing operator (`readout_recomputes`). Combining `transfer_separation` and `build_readout_separation` yields an exact `2 × 2` diagnostic and repair partition:

| Cross-Region Geometry Transfer | Surface Readout Accuracy | Diagnostic Regime | Lawful Intervention |
| :--- | :--- | :--- | :--- |
| **Pass** | **Pass** | `acquired_and_expressed` | Retain state dynamics and readout `ρ` unchanged |
| **Pass** | **Fail** | `computed_unexpressed` | Freeze internal geometry; recalibrate injective readout `ρ` alone |
| **Fail** | **Pass** (in-slice only) | `memorization_local_extraction` | Reject shortcut; train/test across full disjoint Cartesian contrast support |
| **Fail** | **Fail** | `unacquired` | Repair state representation / coupling dynamics; **never** patch by adding a nonlinear recomputing readout |
