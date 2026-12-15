# Quantitative Symbolic Dynamics (QSD)

**Quantitative Symbolic Dynamics (`QSD`)** is a domain-agnostic, machine-checked algebra of reasoning and collective-action operations — formalizing their typed inputs and outputs, their governing algebraic laws, and the rules by which individual operations compose into compound structures across logical, programmatic, multi-agent, and biophysical systems.

Implemented in self-contained **Lean 4** (`0` `sorry`, `0` external dependencies) alongside a zero-dependency exact-rational (`ℚ`) **Python** kernel, `QSD` unifies four interlocking layers:

- **Epoch I — Symbolic, Relational, Constraint, & Non-Monotonic Operations (`14` operators):** Deductive and locally stratified closure, polarity and orientation involutions, equivalence quotients, coordinate projections, qualitative and quantitative ordering, finite disjunction, constraint satisfaction, Dung defeasible support and reinstatement, scoped existence, output policy partitioning, and injective readout.
- **Epoch II — Embodied Pointer, Resource, Circulation, & Multiscale Operations (`7` operators):** Reader–writer couplings (`K = R A^T = S + N`), Lie and holonomy commutators with feedback resolvents, frame-safe pre-paid resource transduction, Kirchhoff–Hodge path currents, midpoint-preserving quadratic forms, minimax/desirability/territory-guarded coordination, and rectangular coarse-graining across scales.
- **Weave Algebra & Exact Extension Calculus:** Multi-component port graphs (`mixture < parallel < dataflow < interlocked`) wiring heterogeneous Epoch-I and Epoch-II modules under explicit soundness contracts (`P1–P4`), paired with presheaf incremental assembly over strict dependency posets.
- **Constructive Relative Completeness & Differential Intake:** Law-derived contrast grids (`FLIP / HOLD / TRANSFER`), context-conditioned fiber dispositions, and `55` constructive impostor-separation obligations that turn post-hoc error hunting into prospective mathematical prediction — sealing heuristic shortcut basins in neural training curricula, scanning software for silent logic bugs, and forecasting when coupled agents or cells will coordinate or deadlock before running an experiment.

---

## One-Screen Walkthrough: Compose, Coarse-Grain, & Verify

One minimal script shows `QSD` wiring a cross-epoch system, decomposing and completing a coarse-grained dynamical projection, checking order-independent assembly against a global obstruction, and auditing obligation necessity:

```python
from qsd import (
    Atom,
    Component,
    DependencyPoset,
    InstantiationRule,
    PointerTriggerRule,
    Port,
    RealizationPresheaf,
    Rule,
    Weave,
    action,
    complete_lumpable_projection,
    conflict_falsifier_witness,
    defect_decomposition,
    make_realization,
    moore_penrose_right_section,
    verify_registry_necessity_and_impostor_separation,
    weave_closure,
)

# 1. Compose Across Epochs (`Weave`): Horn rule -> pre-paid resource port -> grounded arbiter
spend = action("step", pre={"ready"}, delete={"ready"}, add={"done"}, cost=(3,), gain=(1,))
overdraft = action("extra", pre={"done"}, delete=set(), add={"more"}, cost=(4,), gain=(0,))

def run_weave(facts):
    w = Weave(
        components=(
            Component("plan", "horn", {"facts": facts, "rules": [Rule((Atom("go", ("u",)),), Atom("run", ("u",)))]}),
            Component("budget", "pointer_action", {
                "mode": "transduce", "state": {"ready"}, "resources": (5,), "export_predicate": "cone",
                "iota": [PointerTriggerRule(Atom("run", ("u",)), spend), PointerTriggerRule(Atom("over", ("u",)), overdraft)],
            }),
            Component("arbiter", "grounded", {
                "arguments": ["approve", "veto"], "attacks": [],
                "iota": [InstantiationRule(Atom("cone", ("breach",)), "veto", ("approve",))],
                "export": {"approve": "status"},
            }),
        ),
        ports=(Port("plan", "budget", "horn"), Port("budget", "arbiter", "pointer_action")),
    )
    return weave_closure(w)["arbiter"]

assert Atom("status", ("approve",)) in run_weave([Atom("go", ("u",))])
assert Atom("status", ("approve",)) not in run_weave([Atom("go", ("u",)), Atom("over", ("u",))])

# 2. Coarse-Grain & Complete (`cgr`): separate rescalable macro bias from missing state coordinates
pi = ((1, 1, 0, 0), (0, 0, 1, 1))
lam = moore_penrose_right_section(pi)

phi_rescalable = ((2, 1, 0, 0), (0, 1, 0, 0), (0, 0, 2, 3), (0, 0, 1, 0))
split_scale = defect_decomposition(pi, lam, phi_rescalable, ((1, 0), (0, 1)))
assert split_scale.lumpable is True and split_scale.induced_macro == ((2, 0), (0, 3))

phi_hidden = ((2, 2, 0, 0), (0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 0, 1))
split_hidden = defect_decomposition(pi, lam, phi_hidden, ((2, 0), (0, 1)))
lifted = complete_lumpable_projection(pi, phi_hidden)
assert split_hidden.lumpable is False and lifted.added_rows == 1 and lifted.decomposition.lumpable is True

# 3. Assemble & Audit (`ExtensionCalculus` & `cells.py`): sibling exchange, global conflict, & 55 obligations
poset = DependencyPoset.from_presentation(("a", "b", "c"), {"a": (), "b": ("a",), "c": ("a",)})
presheaf = RealizationPresheaf(
    poset=poset,
    carrier_of=lambda dom: tuple(
        make_realization({k: bool((m >> i) & 1) for i, k in enumerate(sorted(dom))})
        for m in range(1 << len(dom))
    ),
)
assert presheaf.verify_sibling_exchange(poset.domain({"a"}), "b", "c", make_realization({"a": True})) is True
assert conflict_falsifier_witness()["total_obstructed"] is True

audit = verify_registry_necessity_and_impostor_separation()
assert audit.total_obligations_verified == 55 and audit.all_true_kernels_pass and audit.all_impostors_separated
```

---

## Architecture of This Repository

1. **Lean 4 Formalization (`lean/` — `8/8` Build Targets, `0` `sorry`, Standard Kernel Axioms Only):**
   - [`lean/QSD/Carriers.lean`](lean/QSD/Carriers.lean): Internal exact rationals (`QRat` with `abs`, triangle inequality, and `ℓ_∞` operator norms), permutation-quotient finite sets (`ExactFiniteSet`), unique candidate selection (`CandidateCarrier`), finite vectors (`FinVec`), and rectangular matrices (`FinMat`).
   - [`lean/QSD/EpochI.lean`](lean/QSD/EpochI.lean): Universal theorems for all `14` Epoch-I operators, the `W1 ≡ W2` stratified-NAF / Dung-grounded equivalence, antecedent-footprint specificity override (`S₁ ⊃ S₂`), `Modus Tollens` and case-splitting, quantifier alternation, Birkhoff ground congruence, context-conditioned contrast-fiber dispositions, the `LawFormFiberBundle` invariant, and `CompletenessRelativeToClass`.
   - [`lean/QSD/EpochII.lean`](lean/QSD/EpochII.lean): Universal theorems for all `7` Epoch-II operators over `QRat` — Onsager–Casimir splits, `GL_k` monoculture invariance vs. chimeric cross-coupling, four-clause territory-guarded complementation, rectangular coarse-graining splits and covariance traces, and linear-horizon `ℓ_∞` perturbation bounds (`‖Π Φ^T - (Φ')^T Π‖_∞ ≤ T ε`).
   - [`lean/QSD/ExtensionCalculus.lean`](lean/QSD/ExtensionCalculus.lean): Universe-polymorphic dependency categories (`rfl` coordinate invariance), realization presheaves, Theorem A (iterated extension decomposition), sibling Exchange, derived antichain Frontiers, Theorem T3 (parallel product factorization), Canonicity, and both formal falsifiers.
   - [`lean/QSD/Weave.lean`](lean/QSD/Weave.lean): Monotone, stratified, and cross-epoch port weaves, contextual complement rejoin (`rejoinOwner?`), four-way return coherence, three-way `D ∘ N_θ` routing, and the Output-Policy Conflict Capacity Law.

2. **Exact-`ℚ` Python Kernel & Facet Registry (`qsd/` — Zero External Dependencies):**
   - [`qsd/sorts.json`](qsd/sorts.json) & [`qsd/registry.py`](qsd/registry.py): Closed `v13` schema (`22` carriers, `21` operators, `33` contrast axes, `25` law forms) paired with `54` `(operator, carrier, facet)` kernel entries (`53` claim-bearing + `1` non-claim-bearing `NAF/naive` audit baseline) and `verify_law_form_fiber_bundle()`.
   - [`qsd/epoch_i.py`](qsd/epoch_i.py), [`qsd/pointer_action.py`](qsd/pointer_action.py), & [`qsd/weave.py`](qsd/weave.py): Exact `fractions.Fraction` and discrete evaluators for Epoch I, Epoch II, and compound multi-component weaves.
   - [`qsd/extension_calculus.py`](qsd/extension_calculus.py), [`qsd/transduction.py`](qsd/transduction.py), & [`qsd/cells.py`](qsd/cells.py): Executable dependency posets, coarse staging vs. extracted facet-level dependency graphs (`derive_facet_dependency_graph`), `T → A → K → O → R → S` differential intake, obligation grid derivation (`derive_grid`), and the `55`-obligation constructive impostor verifier.

3. **Mathematical Specifications (`docs/`):**
   - [`docs/OPERATOR_ALGEBRA.md`](docs/OPERATOR_ALGEBRA.md): Carriers, `21` operators (`54` facets), composition pipelines, shortcut signatures, relative completeness, and the `2 × 2` `build_readout_separation` repair table.
   - [`docs/OPERATOR_LATTICE.md`](docs/OPERATOR_LATTICE.md): Facets and required law forms, two-witness vocabulary admission (`v1 → v13`), coarse vs. facet-level dependency posets, and partial-magma `associativity` falsification.
   - [`docs/EXTENSION_CALCULUS.md`](docs/EXTENSION_CALCULUS.md): Semantic dependency categories vs. presentations, `ExtensionFiber`, Theorem A, Exchange, Frontier Factorization T3, Canonicity, and both falsifiers.
   - [`docs/WEAVE_ALGEBRA.md`](docs/WEAVE_ALGEBRA.md): Compound operational surfaces `W = (C, P)` across `mixture < parallel < dataflow < interlocked`, stratification, `ι` maps, and port contracts `P1–P4`.
   - [`docs/TRANSDUCTION_AND_PEDAGOGY.md`](docs/TRANSDUCTION_AND_PEDAGOGY.md): Unified `G(θ_op, θ_surface)`, four-way return coherence, three-way `D ∘ N_θ` routing, the eight-class intake cascade, and alternating `BUILD → EXPRESS` scheduling.

Originated at **Sophontic** by **Julian D. Michels**, `QSD` emerged from small-model latent-reasoning experiments to formalize reasoning operations and seal heuristic shortcut basins prospectively across artificial and software systems (**Epoch I**), and expanded in **Epoch II** with seven embodied pointer, resource, circulation, saddle, and coarse-graining operators governing multi-agent cybernetic ecologies as well as multicellular dynamics — developed in mathematical convergence with **Michael Levin and his laboratory at Tufts University** (*Pointers into Platonic Space*, 2026). See [`PROVENANCE.md`](PROVENANCE.md) for lineage and attributions.

---

## Operator Summary (`v13`: `21` Operators, `54` `(operator, carrier, facet)` Entries)

The [schema](qsd/sorts.json) lists **25 law forms**. The [operator registry](qsd/registry.py) requires **22 distinct forms** across 21 operators. It also tracks `associativity` by family, since it holds for strict-order composition and fails for some relational tables. The remaining two forms, `transfer_separation` and `build_readout_separation`, apply across the programme. See [The Operator Lattice](docs/OPERATOR_LATTICE.md) for how facets witness these laws.

### Epoch I — Deductive, Relational, Non-Monotonic, Constraint, and Weave Operators (`14` Operators, `37` Entries)

| Operator | Entries | Signature | Governing Algebraic Law |
| :--- | :---: | :--- | :--- |
| `Cl` | `10` | `(Atoms, Rules \| Weave) -> Atoms` | Least fixed point (`Cl(Cl(S)) = Cl(S)`), locally stratified NAF (`NAF/stratified` vs. `baseline_only` `NAF/naive`), `Modus Tollens` & disjunctive case-splitting, partial-magma relational chain/graph closure, strict-order closure, & compound/cross-epoch weaves (`weave/dataflow_monotone_v0`, `weave/stratified_v1`, `weave/cross_epoch_embodied_v1`) |
| `neg` | `1` | `Atom -> Atom` | Polarity involution (`neg(neg(a)) = a`, `neg(a) != a`) |
| `inv` | `3` | `Rel -> Rel` | Orientation involution (`inv(inv(R)) = R`) & anti-automorphism across relations, 10-meta partial magmas (`total_inverse`), and strict orders (`invert_order`) |
| `nf` | `1` | `Entity -> Entity` | Transitive equivalence-closure canonical representative (`nf(nf(x)) = nf(x)`) |
| `pi` | `2` | `(State, Key) -> State` | Idempotent coordinate restriction (`project`) & register-keyed relational surface projection (`project_relation`) |
| `match` | `2` | `Atom x Atom -> Bool` | Polarity-sensitive equivalence (`match(a, neg(a)) = False`) & Birkhoff ground equational congruence (`f(a)=b, g(b)=c |- g(f(a))=c`) |
| `compare` | `4` | `(Carrier, Query) -> Rel/Bool` | Strict transitive DAG ordering, 4-state `qualitative_operand_state` (`gt`/`lt`/`eq`/`distinct_incomparable`), & exact rational (`ℚ`) threshold / named-item comparison |
| `disj` | `2` | `(BranchSet, Query) -> Bool` | Finite branch disjunction (`branch_disj`, `disjunction_exists`) & row-local live-option resolution (`selected_option_live`) |
| `sat` | `3` | `(ConstraintModel, Query) -> Val` | Exact satisfaction over general domains (`finite_sat`), injective ordered slots (`schedule_satisfies`), and finite subset models (`selection_satisfies`) |
| `addr` | `1` | `Scores -> Address` | Row-local rational argmax selection, invariant to sub-maximal distractors |
| `pol` | `1` | `(Set, Atom) -> Label` | Deterministic partition policy (`closed_binary` vs. `open_ternary`) over completed closure |
| `sup` | `4` | `(AttackGraph, Claim) -> State` | Grounded Dung defeasible fixed point, synchronous stage traces (`grounded_trace`), involutive `AttackEdit` restoration, `W1 ≡ W2` stratified overlap, & antecedent-footprint specificity override (`S₁ ⊃ S₂`) |
| `exists` | `2` | `(Scope, Witnesses) -> Bool` | Scoped witness non-emptiness (`Scope intersect Witnesses != empty`) & nested finite-domain quantifier alternation (`forall_exists` vs. `exists_forall`) |
| `rho` | `1` | `Entity -> Label` | Injective non-computing readout homomorphism (`build_readout_separation`) |

### Epoch II — Embodied Pointer, Resource, Circulation, Saddle, and Coarse-Graining Operators (`7` Operators, `17` Entries)

| Operator | Entries | Signature | Governing Algebraic Law |
| :--- | :---: | :--- | :--- |
| `cpl` | `3` | `PointerPair -> CouplingMatrix` | `K = R A^T = S + N` (`Tr(S^T N) = 0`), rank-1 Lagrange saddle (`<= 0`), `GL_k` monoculture invariance vs. chimeric skew (`G != G^-1`) & symmetric sign shift (`G != I`), `3`-node chiral ring gate (`k > 2a`), & `ε`-ball sign stability |
| `comm` | `2` | `(Matrix, Matrix) -> Matrix` | Lie commutator `[A, B] = AB - BA`, group holonomy `ABA^-1B^-1`, loop resolvent `(I - G)^-1`, & actor-matched `[A^c, B^c]` vs. pooled brackets |
| `transduce` | `1` | `(ResourceState, Action) -> State` | Frame-safe update `(S \ Del) U Add` (`Del <= Pre <= S`) gated by pre-paid cone solvency `r - c >= 0` strictly prior to `+ g`, with `η`-ball perturbation margin |
| `flux` | `1` | `PathCurrent -> HodgeVerdict` | Zero-stripped Kirchhoff–Hodge split into symmetric traffic `(F + F^T)/2`, gradient flow, acyclic transport, and directed cycle livelocks (`J^+ > 0`) |
| `quad` | `1` | `(PointerPair, Hessian) -> Quantity` | Midpoint-preserving quadratic form `D^T H(M) D = <vech(H(M)), sym2(D)>` at fixed mean `M = (x_i + x_j)/2` |
| `saddle` | `5` | `GameTree \| Matrix -> Verdict` | Rational minimax/alpha-beta & simplex duality, pure/mixed observation maximin, Todorov desirability superposition vs. coupled-team defect, & 4-clause guarded `OR` rescue (`w_a <= m_a`, `w_a <= p_a`, `w_a & p_b = 0`, `U_a (w_a & p_a & m_a) = U`) |
| `cgr` | `4` | `ScaleMorphism -> DefectSplit` | Right-factored coarse-graining split `Pi Phi - Phi' Pi = (Pi Phi Lambda - Phi') Pi + Pi Phi (I - Lambda Pi)`, Krylov lumpability completion, `m`-stage telescoping, linear-horizon `ℓ_∞` approximate lumpability (`<= T * eps`), & covariance clumping `Tr(M Sigma)` |

---

## Relative Completeness & Scope Boundaries

In `QSD`, `"complete"` has a bounded, constructive mathematical definition (`CompletenessRelativeToClass` in [`lean/QSD/EpochI.lean`](lean/QSD/EpochI.lean) and `verify_registry_necessity_and_impostor_separation()` in [`qsd/cells.py`](qsd/cells.py)):

- Across the `21` operators, `qsd/cells.py` derives **`55` single-operator obligations** (`33` answer-moving contrast axes, `21` same-answer invariances, and `1` non-monotonic `SupportTransition` relation).
- `verify_registry_necessity_and_impostor_separation()` proves constructively that the reference evaluators satisfy all `55` obligations, while omitting **any single** obligation admits an explicit law-violating impostor function that passes every remaining single-operator check.
- **Scope boundaries:** Single-obligation completeness rules out every shortcut in the `55`-impostor registry (`𝓕_reg`). Multi-axis parity/XOR shortcuts across composed operators require full Cartesian product grids (`derive_grid`), simultaneous multi-clause interactions require per-clause witness suites (`tests/test_qsd_formalism.py`), and continuous noise or unmodeled degrees of freedom in physical or biological substrates require empirical dynamical tests beyond rational algebra.

---

## Quickstart & Verification

### 1. Build the Lean 4 Formalization (`8/8` Targets, `0` `sorry`, `0` External Dependencies)

Requires [Lean 4](https://lean-lang.org/) (`elan`, `v4.32.2` pinned in `lean/lean-toolchain`):

```bash
cd lean
lake build
```

### 2. Run the Exact-`ℚ` Python Kernel & Test Suite

Requires Python `>= 3.10` (`pytest` for running tests):

```bash
python3 -m pip install -e ".[test]"
python3 -m pytest -q
```

Additional coupling, territory-guarded coordination, argumentation-overlap, and intake-routing examples:

```python
from fractions import Fraction
from qsd import (
    gauge_twin_chimera,
    guarded_or_rescue,
    inert_load_routing_witness,
    validate_registry,
    verify_w1_w2_overlap,
)

# 1. Coupled G = -I twins: identical homogeneous self-coupling (+2), zero skew, reversed cross-coupling (-2)
twin = gauge_twin_chimera((1, 1), (1, 1), ((-1, 0), (0, -1)))
assert twin.monoculture_hold is True and twin.chimera_skew == Fraction(0)
assert twin.chimera_symmetric == Fraction(-2) and twin.chimera_moves is True

# 2. Four-clause territory-guarded OR rescue on Borromean 4-bit masks (11, 12, 6)
masks = (0b1011, 0b1100, 0b0110)
assert guarded_or_rescue(masks, (0b1001, 0b0100, 0b0010), (0b1001, 0b0100, 0b0010), universe_bits=4).rescued is True
bad = guarded_or_rescue(masks, (0b0100, 0b0010, 0b1001), (0b0100, 0b0010, 0b1001), universe_bits=4)
assert bad.rescued is False and bad.incompetent_writes == (0, 1, 2)

# 3. Stratified-NAF / Dung-grounded overlap (W1 == W2) & D o N_theta inert-load routing
assert verify_w1_w2_overlap(("claim", "a", "b"), (("a", "claim"), ("b", "a")), "claim").overlap_agrees is True
assert inert_load_routing_witness()["inert_load_route"] == "theta_op_factor"
assert len(validate_registry()) == 54
```

See also [`examples/heuristic_null_pair.py`](examples/heuristic_null_pair.py) (`python3 examples/heuristic_null_pair.py`) for a standalone abstract demonstration of marginal-matched counterfactual flip pairs, partial-magma strict-uniqueness gating, and fixed-point-free codebook permutation.

---

## Citation

Michels, J. D. (2026). *Quantitative Symbolic Dynamics* (v0.13.0). Sophontic Inc. [Release](https://github.com/SophonticAI/Quantitative-Symbolic-Dynamics/releases/tag/v0.13.0) · [Citation metadata](CITATION.cff)

## Companion Empirical & Generator Release

This repository intentionally stays pure mathematics (`0` external dependencies, `0` NLP corpora or neural checkpoints). For the empirical study, counterfactual evaluation suite, and `QSD`-backed heuristic-null synthetic curriculum generators built on Epoch I of this algebra, see the companion release:

| Companion Repository | Scope | Relationship to `QSD` |
| :--- | :--- | :--- |
| [**Geometric Reasoner 124M v1.0.0**](https://github.com/SophonticAI/Geometric-Reasoner-124M/releases/tag/v1.0.0) | Fourteen papers, the 3,000-pair counterfactual evaluation (3,000 strict flips for the reasoner and 31 for vanilla GPT-2), the Perturbation Paradigm toolkit, and counterfactual generators | The Horn, kinship, and conditional-argument generators call the public `qsd` kernel. The evaluation’s original benchmark builders and the passage-edit generator use local checks. |

---

## Repository Layout

```text
Quantitative-Symbolic-Dynamics/
  README.md                     Algebraic overview, walkthrough, operator summary, and quickstart
  PROVENANCE.md                 Lineage of Epoch I & Epoch II and pure-math boundary
  LICENSE                       Dual CC-BY-4.0 (prose/Lean) & Patent-Reserving BSD-3-Clause (Python)
  NOTICE                        Copyright and patent-reservation notice
  pyproject.toml                Zero-dependency Python package configuration
  examples/
    heuristic_null_pair.py      Abstract marginal-matched flip pair & strict-uniqueness demo
  docs/
    OPERATOR_ALGEBRA.md         Carriers, 21 operators (54 entries), pipelines, & 2x2 repair table
    OPERATOR_LATTICE.md         Law-form fiber bundle, v1->v13 gate, two-grain posets, & magma witness
    EXTENSION_CALCULUS.md       Semantic dependency categories, Theorem A, Exchange, T3, & both falsifiers
    WEAVE_ALGEBRA.md            Compound & cross-epoch port graphs W=(C,P), stratification, & P1-P4
    TRANSDUCTION_AND_PEDAGOGY.md  D o N_theta 3-way routing, T->A->K->O->R->S intake, & BUILD->EXPRESS
  lean/
    lean-toolchain              Pinned Lean 4 toolchain (v4.32.2)
    lakefile.toml               Lake build configuration (8 build jobs)
    QSD.lean                    Root module importing all 5 QSD Lean modules
    QSD/
      Carriers.lean             Exact rationals (QRat, abs), ExactFiniteSet, CandidateCarrier, FinVec, & FinMat
      EpochI.lean               Universal proofs of all 14 Epoch-I operators, W1==W2, fiber bundle, & completeness
      EpochII.lean              Universal proofs of all 7 Epoch-II operators & QRat l_inf stability bounds
      ExtensionCalculus.lean    Universe-polymorphic dependency categories, presheaf fibers, T2-T3, & falsifiers
      Weave.lean                Monotone, stratified, & cross-epoch weaves, rejoinOwner?, & 4-way return coherence
  qsd/
    __init__.py                 Public Python API
    sorts.json                  Machine-readable sort, operator, factor, and law schema (v13)
    registry.py                 54 (operator, carrier, facet) entries & Facet->>Operator->>LawForm validator
    epoch_i.py                  Epoch-I evaluators, NAF/stratified, grounded trace, W1==W2, specificity, & MT
    pointer_action.py           Exact Fraction Epoch-II evaluators & l_inf approximate-lumpability / margin bounds
    weave.py                    Compound & cross-epoch (POINTER_ACTION_ADAPTER) weave evaluator & P1-P4 verifier
    extension_calculus.py       Executable dependency posets, presheaf fibers, & two-grain lattice builders
    transduction.py             3-way D o N_theta router, 4-way return coherence, intake cascade, & pedagogy
    cells.py                    Obligation grid deriver, fiber dispositions, & 55-obligation impostor verifier
  tests/
    test_qsd_formalism.py       Comprehensive unit, README-exec, weave, extension, intake, & adversarial suite
```

## License & Patent Reservation

Mathematical prose, schemas, and Lean 4 formalizations are licensed under **CC-BY-4.0** (no patent license granted). Python reference kernels are licensed under the **BSD 3-Clause License with Explicit Patent Reservation** (all patent rights reserved to Sophontic Inc.). See [`LICENSE`](LICENSE).
