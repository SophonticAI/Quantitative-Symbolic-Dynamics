# The Operator Lattice & Admission Discipline

*Why the operator vocabulary has its current structure, how operations are keyed by `(operator, carrier, facet)` rather than bare name, how coarse extension-round staging (`derive_operator_lattice`) relates to programmatically extracted facet-level dependencies (`derive_facet_dependency_graph`), and why per-family laws such as `associativity` are witnessed empirically rather than assumed axiomatic.*

---

## 1. Law-Form Grouping & Two-Witness Vocabulary Growth

Two architectural rules govern how `QSD` organizes and extends its operator vocabulary (`qsd/sorts.json` `v13`):

1. **Executable dispatch is keyed by `(operator, carrier, facet)`.**
   Each of the 54 entries in [the registry](../qsd/registry.py) belongs to one operator. The 53 claim-bearing entries cover all 21 operators. The remaining entry is the `NAF/naive` baseline.

   An operator can require several law forms, and several operators can require the same form. For example, `inv` requires both `involution` and `anti_automorphism`, while `neg` also requires `involution`. The 23 operator–law pairs in `CANONICAL_OPERATOR_LAW_FORMS` therefore use 22 distinct forms. At import time, `verify_law_form_fiber_bundle()` checks that each required form has a witness among the operator’s claim-bearing entries and that none of those entries falsifies a required form. The corresponding Lean structure is [`LawFormFiberBundle`](../lean/QSD/EpochI.lean).

   - `neg` has one facet `(neg, atom, polarity/involution)` governed by `involution`;
   - `Cl` spans monotone Horn closure (`horn/least_fixed_point`), locally stratified NAF (`NAF/stratified`), classical contrapositive & disjunctive case-splitting (`clause/modus_tollens_and_case_split`), partial-magma relational chain and graph closure (`relational/partial_magma_uniqueness`, `relational/graph_closure`), associative strict-order closure (`ordering/transitive_closure`), and compound / cross-epoch weaves (`weave/dataflow_monotone_v0`, `weave/stratified_v1`, `weave/cross_epoch_embodied_v1`; see [WEAVE_ALGEBRA.md](WEAVE_ALGEBRA.md));
   - `sat` separates general finite variable satisfaction (`finite_domain/modal_satisfaction`), injective ordered-slot assignments (`schedule/ordered_slot_assignments`), and finite subset selection (`selection/finite_subset_models`);
   - `sup` separates active-subgraph defeat (`argumentation/grounded_defeat`), synchronous characteristic stage traces (`grounded/stage_trace`), the `W1 ≡ W2` stratified overlap theorem (`argumentation/w1_w2_stratified_overlap`), and antecedent-footprint specificity override (`specificity/antecedent_footprint_override`);
   - `cpl` has three facets separating Onsager–Casimir channel rank, `GL_k` monoculture-vs.-chimera gauge twins, and the 3-node chiral ring Hopf threshold;
   - `saddle` has five explicit facets (`minimax/tree_duality_q`, `minimax/zero_sum_simplex_q`, `minimax/observation_quotient_q`, `desirability/linear_bellman_q`, and `coalition/guarded_or_rescue_u32`) grouped under the two shared law forms `minimax_duality` and `coalition_obstruction`;
   - `cgr` has four explicit facets (`intertwiner/defect_split_and_krylov_q`, `intertwiner/multiscale_telescope_q`, `intertwiner/covariance_clumping_q`, and `intertwiner/approximate_lumpability_bound_q`) grouped under `intertwining_lumpability`.

2. **Two-Witness `sort_extension` Gate (`v1` $\to$ `v13`):**
   `sorts.json` grew append-only from an initial **`8`-operator core (`v1`)** — `Cl`, `neg`, `nf`, `pi`, `match`, `addr`, `pol`, and `rho` — admitting a new operator only when:
   - **(a) Existing Operations Could Not Express the Governing Law (`kernel_gap`),** and
   - **(b) At Least Two Structurally Distinct Witnesses Instantiated the Law (`support_strength`):** Vocabulary admission requires `multi_instance` or `cross_family` standing across distinct carriers or realizations:
     - `v5` (`inv`): admitted when relational orientation inversion and strict-order inversion both satisfied `inv(inv(R)) = R` and `inv(R ∘ S) = inv(S) ∘ inv(R)`, proving orientation is distinct from truth polarity (`neg`).
     - `v8` (`sup`): admitted when stratified negation-as-failure and Dung grounded attack graphs agreed on their overlap while cyclic attack graphs required grounded fixed-point evaluation (`non_monotonicity`).
     - `v9` (`exists`), `v10` (`compare`), `v11` (`disj`), `v12` (`sat`): admitted across paired qualitative/quantitative and ordered/set-selection witnesses, bringing Epoch I to `14` operators.
     - `v13` (`cpl`, `comm`, `transduce`, `flux`, `quad`, `saddle`, `cgr`): admitted when monotone deductive closure (`Cl`) met embodied non-reciprocal couplings, resource-spending actions, cyclic zero-progress currents, coalition deadlocks, and dispersive coarse-graining.

---

## 2. Two Executable Dependency Grains: Coarse Operator Staging vs. Fine Facet Poset

Because a single operator symbol groups multiple `(operator, carrier, facet)` realizations (`Section 1`), `qsd/extension_calculus.py` exposes **two distinct executable dependency objects** rather than conflating whole-operator curriculum staging with facet-level law dependencies:

1. **Coarse Whole-Operator Extension Rounds (`derive_operator_lattice()`, `LATTICE_NODES` / `LATTICE_EDGES`):**
   An explicit authored presentation of whole-operator staging rounds (`L0`–`L4` and `epoch_ii_parallel`), validated by `DependencyPoset` for irreflexivity, transitivity, cycle-freedom, coordinate invariance, and `Frontier` antichain pairwise incomparability (`verify_lattice_antichains()`). At whole-operator grain, `cpl`, `comm`, `transduce`, `flux`, `quad`, `saddle`, and `cgr` form an antichain (`epoch_ii_parallel`) above `"carrier"` because **each** owns at least one standalone foundational facet (`couple_pointers`, `commutator`, `transduce`, `decompose_path_current`, `homophily_energy`, `minimax`, `defect_decomposition`) that evaluates directly over its typed carrier without invoking any other Epoch-II operator.
2. **Programmatically Extracted Facet-Level Poset (`derive_facet_dependency_graph()`):**
   Indexed by the `53` claim-bearing `(operator, carrier, facet)` keys of `qsd/registry.py` — with zero hand-authored edge table. Every edge (`FacetDependencyEdge`) and co-emergence link (`FacetCoemergenceLink`) is extracted at runtime from (a) live Python `ast` call-graph analysis across `qsd/epoch_i.py`, `qsd/pointer_action.py`, and `qsd/weave.py`, and (b) context-conditioned contrast clauses in `qsd.cells.CONTRAST_FIBER_DISPOSITION_RULES`. Calling `fg.compare_with_coarse_operator_lattice()` machine-checks that every operator in `epoch_ii_parallel` possesses at least one standalone base facet while returning all cross-operator composite-facet refinements.

Across those two grains, three structural relations appear:

- **`A < B` (Strict Precedence):** Evaluating `B` presupposes `A` — either at facet grain (`fg.facet_precedes(f_A, f_B)` in `derive_facet_dependency_graph()`) or as a coarse curriculum-round prerequisite (`lat.poset.lt(n_A, n_B)` in `derive_operator_lattice()`).
- **`A ≍ B` (Co-Emergence):** `A` and `B` each have standalone `rank == 0` minimal definitions, while a load-bearing contrast clause couples them across composition depth (`FacetCoemergenceLink` on `(neg, atom, polarity/involution) ≍ (Cl, atom, horn/least_fixed_point)`: `negate(a)` is standalone on `Atom`, whereas `CONTRAST_FIBER_DISPOSITION_RULES` couples `polarity` with `closure_support` in signed Horn queries).
- **`A ∥ B` (Independence / Antichain):** Neither references the other (`lat.poset.incomparable(a, b)` on coarse staging blocks, `fg.facet_incomparable(f_A, f_B)` on standalone facets).

### Coarse Staging vs. Extracted Facet Precedence

| Relation | Executable Query (`qsd.extension_calculus`) | Governing Mechanism |
| :--- | :--- | :--- |
| `carrier < match`, `carrier < Cl¹ < Cl*`, `match < addr`, `composition < {nf, inv}` | `derive_operator_lattice()` (`LATTICE_EDGES`) | Coarse curriculum-round staging (`argmax_addr` is standalone over `index -> Q` at facet grain; candidate-scoring suites stage `match` before `addr`) |
| `cpl ∥ comm ∥ transduce ∥ flux ∥ quad ∥ saddle ∥ cgr` (base facets) | `derive_operator_lattice()` (`epoch_ii_parallel`) & `fg.standalone_base_facets(op)` | Every Epoch-II operator owns $\ge 1$ standalone carrier-direct base facet |
| `(inv, atom, relational/total_inverse) < (Cl, atom, relational/graph_closure)` | `fg.facet_precedes(...)` (`ast_call_graph`) | `close_relation_graph` closes edges under `total_inverse` and `project_relation` (`pi`) |
| `(Cl, ordering, ordering/transitive_closure) < (compare, ordering, qualitative/*)` | `fg.facet_precedes(...)` (`ast_call_graph`) | Qualitative `compare` queries evaluate over `transitive_order_closure` |
| `(Cl, atom, horn/least_fixed_point) < (pol, label, partition/closed_vs_open)` | `fg.facet_precedes(...)` (`fiber_disposition_context`) | `apply_policy(closed_atoms, ...)` partitions a settled `Cl` closure state |
| `(neg, atom, polarity/involution) < (pol, label, partition/closed_vs_open)` | `fg.facet_precedes(...)` (`ast_call_graph`) | `open_ternary` policy consults `negate(query)` membership |
| `(neg, atom, polarity/involution) ≍ (Cl, atom, horn/least_fixed_point)` | `fg.coemergent_links` (`CONTRAST_FIBER_DISPOSITION_RULES`) | Standalone `negate(a)` at depth `0` coupled with `closure_support` in signed Horn queries |
| `{(Cl, atom, NAF/stratified), (sup, ..., grounded/stage_trace)} < (sup, ..., w1_w2_stratified_overlap)` | `fg.facet_precedes(...)` (`ast_call_graph`) | `verify_w1_w2_overlap` evaluates stratified `Cl` against Dung grounded `sup` |
| `(cpl, pointer_pair, channel/onsager_casimir_rank_q) < (saddle, coupling_matrix, desirability/linear_bellman_q)` | `fg.facet_precedes(...)` (`ast_call_graph`) | `team_coupling_bellman_defect` evaluates coupled transition perturbations via `couple_pointers` |
| `(quad, pointer_pair, sym2/midpoint_homophily_q) < (cgr, scale_morphism, intertwiner/covariance_clumping_q)` | `fg.facet_precedes(...)` (`ast_call_graph`) | `clumping_covariance` coarse-grains `homophily_energy` quadratic forms to yield `Tr(M Σ)` |
| `{Epoch-I & Epoch-II port facets} < (Cl, atom, weave/cross_epoch_embodied_v1)` | `fg.facet_precedes(...)` (`ast_call_graph`) | `weave_closure` stratifies across monotone, grounded, and `pointer_action` port adapters |

### Facet-Level vs. Name-Level Placement (`pi`, `saddle`, `cgr`)

An operator's position in the dependency order belongs to its **concrete `(operator, carrier, facet)` cells**, not merely its bare operator name:
- For `pi`, flat key restriction `(pi, projection_key, state/coordinate_restriction)` (`project(s, k)`) has `rank == 0` in `derive_facet_dependency_graph()`, whereas register projection inside multi-step relational graph closure `(Cl, atom, relational/graph_closure)` sits strictly above `(pi, projection_key, relational/register_projection)` and `(inv, atom, relational/total_inverse)`.
- For `saddle` and `cgr`, tree minimax `(saddle, game_tree, minimax/tree_duality_q)` and linear defect splitting `(cgr, scale_morphism, intertwiner/defect_split_and_krylov_q)` sit at `rank == 0` (justifying `epoch_ii_parallel`), whereas team Bellman coupling `(saddle, coupling_matrix, desirability/linear_bellman_q)` sits strictly above `cpl` and quadratic clumping `(cgr, scale_morphism, intertwiner/covariance_clumping_q)` sits strictly above `quad`.

---

## 3. Falsifiable Per-Family Laws: The Partial-Magma Lesson (`associativity`)

Even classical algebraic properties are treated in `QSD` as **per-family witnessed laws** (`LawStatus` in `qsd/registry.py`) rather than universal axioms.

In `v1`, relational composition along a shared entity was informally described as a "partial monoid" (assuming associativity `(a ∘ b) ∘ c = a ∘ (b ∘ c)` wherever both bracketings are defined). Auditing concrete relational tables falsified that assumption on defined triples (formalized in [`lean/QSD/EpochI.lean`](../lean/QSD/EpochI.lean) `partial_magma_associativity_falsifiable` and executable in `qsd.check_partial_magma_associativity`):

- On **strict orderings** (`gt ∘ gt = gt`, `lt ∘ lt = lt`), `associativity` has standing `multi_instance` (`strict_order_composition_associative` in `EpochI.lean`).
- On **general relational tables**, binary composition is only a **partial magma** (`associativity` has standing `falsified` in `qsd/registry.py` rows `(Cl, atom, relational/partial_magma_uniqueness)` and `(Cl, atom, relational/graph_closure)` — including the 10-element `CANONICAL_RELATIONAL_SYSTEM` where `(partner ∘ child) ∘ inv-grand = inv-child ≠ inv-affinal = partner ∘ (child ∘ inv-grand)` on `1/15` defined triples, proved in `EpochI.lean` `RelMeta.canonical_nonassociative_triple`). Where a family's table fails associativity, left-folding a chain picks an arbitrary bracketing; per-instance soundness requires evaluating all parenthesizations (`compose_chain_all_bracketings` / `close_relation_graph`) and gating emission on **strict uniqueness** (`compose_chain_strict_unique`, `is_strictly_unique`, and weave port contract `P2` in [WEAVE_ALGEBRA.md](WEAVE_ALGEBRA.md)).

For the programmatic lattice builders (`derive_operator_lattice`, `derive_facet_dependency_graph`, `verify_lattice_antichains`) and the formalization of rounds as derived antichain frontiers over dependency categories, see [EXTENSION_CALCULUS.md](EXTENSION_CALCULUS.md) and [TRANSDUCTION_AND_PEDAGOGY.md](TRANSDUCTION_AND_PEDAGOGY.md).
