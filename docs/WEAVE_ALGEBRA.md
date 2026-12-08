# The Weave Algebra — Compound Operational Surfaces

*Machine-checked in [`lean/QSD/Weave.lean`](../lean/QSD/Weave.lean) and implemented in [`qsd/weave.py`](../qsd/weave.py). Specifies how heterogeneous `QSD` operator structures across Epoch I (`horn`, `relational`, `ordering`, `grounded`) and Epoch II (`pointer_action` via `POINTER_ACTION_ADAPTER`) compose into multi-component port graphs `W = (C, P)` while preserving exact least-fixed-point ground truth, per-instance non-associativity gating, and fail-loud cross-kernel and cross-epoch stratification.*

---

## 1. The Compound Object & Four-Grade Coupling Ladder

A **weave** `W = (C, P)` consists of a finite tuple of typed operator `Component` nodes `C` and a finite tuple of directed `Port` edges `P = (source, target, adapter_family)` through which derived atoms from `source` enter `target`'s input view. A single-component weave with `P = ()` reduces identically to a standalone single-operator kernel.

Multi-operational systems sit on a strict four-grade coupling ladder (`CouplingGrade` in `lean/QSD/Weave.lean`):

| Grade | Rank | Structural Coupling | Authoritative Oracle |
| :--- | :---: | :--- | :--- |
| **`mixture`** | `0` | Disjoint instances exercising single operations | Per-instance single-kernel oracle |
| **`parallel`** | `1` | Multiple components inside one instance, zero cross-ports (`P = ∅`) | Independent product of component closures |
| **`dataflow`** | `2` | Acyclic monotone port DAG | Single-pass topological evaluation (`evaluate_dataflow`) |
| **`interlocked`** | `3` | Cyclic monotone port graph or non-monotone defeat across ports | Joint least fixed point (`evaluate_fixed_point`) or cross-kernel stratification (`evaluate_stratified`) |

---

## 2. The Monotone Weave Composition Theorem & Dataflow Corollary

Every monotone component `i` (`horn` with `facet='monotone'`, `relational` graph closure, and `ordering` transitive closure) embeds into the shared union `Atom` carrier via a module-declared `Adapter` (`HORN_ADAPTER`, `RELATIONAL_ADAPTER`, `ORDERING_ADAPTER`) and defines an extensive, monotone step operator $F_i(S) = S \cup \mathrm{step}_i(S \cap A_i)$.

- **Monotone Weave Theorem (`weaveIter_subset_of_fixedPoint`, `weaveFixed_perm_iff` in `Weave.lean`; `evaluate_fixed_point` in `qsd/weave.py`):**
  On any finite union carrier — **including cyclic monotone port graphs** — iterating component closures and port exports from the initial input views reaches the unique joint least fixed point $\mathrm{Cl}_W$ (Knaster–Tarski), and the set of joint fixed points is **invariant under every permutation of component evaluation order** (`isWeaveFixed_iff_forall_mem`, `weaveFixed_perm_iff`).
- **Acyclic Dataflow Corollary (`acyclic_two_stage_dataflow_fixed` in `Weave.lean`; `evaluate_dataflow` in `qsd/weave.py`):**
  When the port graph `P` is a DAG, topological single-pass evaluation (`evaluate_dataflow`) coincides identically with `evaluate_fixed_point`. Calling `evaluate_dataflow` on a cyclic port graph raises `WeaveCycleError` fail-loud.

---

## 3. Cross-Kernel & Cross-Epoch Stratification and Explicit `ι` Maps (Interlocked Grade)

Three component flavors consult **absence, defeat, resource consumption, or territory/flow interference** over incoming port atoms and are therefore non-monotone:
1. **`horn` with `facet='NAF/stratified'`:** Consults absence of positive atoms in completed lower strata via `closure_stratified` (note: unstratified `'NAF/naive'` is `claim_bearing=False` in `qsd/registry.py` and is **rejected at validation** by `validate_weave` so rule-order-dependent NAF can never enter a weave).
2. **`grounded` (`sup` W2):** Abstract argumentation graphs operate over `arguments` and `attacks`, **not** relational `Atom`s, so no ambient embedding exists. A `grounded` component with port inflow must declare an explicit declarative **`InstantiationRule` map `ι`** (`atom ↦ (argument_id, attacks)` inside its closed base argument set) together with an `export` map (`argument_id ↦ predicate`, exporting **supported (`in`) arguments only** so internal `undec` cycles remain encapsulated).
3. **`pointer_action` (`POINTER_ACTION_ADAPTER` — Cross-Epoch Embodied Ports across `transduce`, `cpl`, `flux`, `saddle`, `cgr`):** Adding an extra cost-bearing trigger (`transduce`), an opposite-direction edge current (`flux`), or a cross-territory write (`saddle` `guarded_or_rescue`) can flip feasibility from `true` to `false` (`embodied_port_nonmonotone_witness` in `Weave.lean`). Embodied components therefore bind incoming port atoms via declarative `PointerTriggerRule` `ι` maps, export typed verdict atoms on `export_predicate`, and sit in the stratified tier (`cross_epoch_stratified_unique` in `Weave.lean`), rejecting unindexed consuming feedback loops with `WeaveNonStratifiableError`.

`weave_strata` and `evaluate_stratified` lift Przymusinski stratification to component grain:
- Every port induces a positive constraint $\sigma(\mathrm{source}) \le \sigma(\mathrm{target})$;
- Every port entering a negative-edge consumer (`grounded` or `NAF/stratified` carrying negated premises) induces a strict constraint $\sigma(\mathrm{source}) + 1 \le \sigma(\mathrm{target})$;
- Strata evaluate bottom-up, running the monotone fixed point within each stratum over settled lower-stratum exports;
- Any **cross-kernel negative cycle** provably admits no valid stratum assignment (`no_stratification_for_negative_cycle` in `Weave.lean`) and raises `WeaveNonStratifiableError` fail-loud.

On locally stratifiable defeat structures, encoding defeat via `NAF/stratified` (`W1`) and via `grounded` + `ι` (`W2`) yields identical `supported / undermined` verdicts (`w1_iff_w2_grounded_on_stratified_dag` in `EpochI.lean` and `verify_w1_w2_overlap` in `qsd/epoch_i.py`).

---

## 4. Port Soundness Contracts (`P1`–`P4`)

Every weave enforces four composite-level soundness gates; any violation rejects the **entire composite weave** naming the offending component and port:

| Contract | Stage | Enforcement Rule | Exception |
| :--- | :--- | :--- | :--- |
| **`P1` (Type Soundness)** | Validation | Port `adapter_family` must match `source.family` and carrier sort (`atom`), and `grounded` `ι`/export targets must stay inside the closed argument set. | `WeaveValidationError` |
| **`P2` (Port-Grain Uniqueness)** | Validation & Evaluation | Registry-driven: any family carrying `LawStatus('associativity', 'falsified')` in `qsd/registry.py` (`relational`) must derive **exactly one** canonical meta-relation per exported edge (`len(metas) == 1`, pre-`pi`). Ambiguous bracketings (e.g., `(partner ∘ child) ∘ inv-grand` yielding `{inv-child, inv-affinal}`) are rejected before crossing the port. | `WeavePortError` |
| **`P3` (Fail-Loud Propagation)** | Evaluation | Component kernel rejections (`InconsistentOrderError`, `NonStratifiableError`, `ContradictionError`, `MultiFreeVariableError`, `EpochIKernelError`) propagate as composite rejections — never silently dropped. | `WeaveComponentError` |
| **`P4` (Port Exclusivity & Inertness)** | Validation & Evaluation | **Static (`validate_weave`):** Unported component pairs must have disjoint authored predicate vocabularies. **Dynamic (`audit_p4`):** Re-evaluating every component on its native inputs plus declared incoming port exports alone must match its own-vocabulary closure identically. | `WeaveValidationError` / `WeavePortError` |
