# Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
# Licensed under the BSD 3-Clause License with Explicit Patent Reservation (no patent license granted); see ../LICENSE.

"""Executable `(operator, carrier, facet)` kernel registry and witness-standing validator.

Why `QSD` keys operations by `(operator, carrier, facet)` rather than bare operator name:
- An operator name (`Cl`, `cpl`, `saddle`, `cgr`, ...) groups operations that share a
  governing algebraic law form (`closure`, `bilinear_coupling`, `minimax_duality` /
  `coalition_obstruction`, `intertwining_lumpability`, ...).
- The executable unit of dispatch and empirical falsification is the three-coordinate
  tuple `(operator, carrier, facet)` (`KernelEntry`). A single operator like `Cl` spans
  monotone Horn closure, locally stratified NAF closure (`NAF/stratified`), non-associative
  partial-magma relational closure (`associativity` falsified on concrete tables, restored
  per-instance by a strict-uniqueness gate and weave `P2`), associative strict-order closure,
  and compound multi-component weaves (`weave/dataflow_monotone_v0`, `weave/stratified_v1`).
- Unstratified order-dependent NAF (`Cl / atom / NAF/naive`) is explicitly recorded with
  `status='baseline_only'` and `claim_bearing=False` so intake detectors recognize it while
  barring it from backing scientific claims or entering compound weaves.
- The operator vocabulary (`21` at `sorts.json` v13: `8` at v1, `14` by v12, `21` at v13)
  grows append-only under the two-witness `sort_extension` gate.
"""

from __future__ import annotations

import builtins
from dataclasses import dataclass
import importlib
import json
from pathlib import Path
from typing import Any, Callable

_SORTS_PATH = Path(__file__).resolve().parent / "sorts.json"

VALID_STATUS = ("integrated", "candidate_witnessed", "baseline_only")
CANDIDATE_OPERATORS: tuple[str, ...] = ()
CANDIDATE_CARRIERS: tuple[str, ...] = ()


class RegistryError(ValueError):
    """Raised when `REGISTRY` violates schema membership, facet uniqueness, or callable resolution."""


@dataclass(frozen=True)
class LawStatus:
    """Standing of one `law_form` on a specific `(operator, carrier, facet)` entry."""

    law_form: str
    support: str
    note: str = ""

    @property
    def support_strength(self) -> str:
        return self.support


@dataclass(frozen=True)
class KernelEntry:
    """One executable `(operator, carrier, facet)` realization in the QSD kernel."""

    operator: str
    carrier: str
    facet: str
    module: str
    oracle: str
    status: str = "integrated"
    claim_bearing: bool = True
    teacher: str | None = None
    raises: tuple[str, ...] = ()
    laws: tuple[LawStatus, ...] = ()
    notes: str = ""

    @property
    def key(self) -> tuple[str, str, str]:
        return (self.operator, self.carrier, self.facet)


REGISTRY: tuple[KernelEntry, ...] = (
    # --- Epoch I: Deductive, Relational, Non-Monotonic, Constraint, & Weave Facets ---
    KernelEntry(
        operator="Cl",
        carrier="atom",
        facet="horn/least_fixed_point",
        module="epoch_i",
        oracle="closure",
        teacher="closure_with_provenance",
        raises=("EpochIKernelError", "MultiFreeVariableError"),
        laws=(
            LawStatus(
                "closure",
                "multi_instance",
                "Extensive, monotone, idempotent least fixed point of ground/polarized Horn rules.",
            ),
        ),
        notes="Order-independent deductive closure over ground atoms and variable-bearing Horn rules.",
    ),
    KernelEntry(
        operator="Cl",
        carrier="atom",
        facet="NAF/stratified",
        module="epoch_i",
        oracle="query_stratified",
        teacher="closure_with_provenance_stratified",
        raises=("NonStratifiableError", "ContradictionError", "MultiFreeVariableError", "EpochIKernelError"),
        laws=(
            LawStatus(
                "closure",
                "multi_instance",
                "Per-stratum least fixed point; unique perfect model under Przymusinski local stratification.",
            ),
        ),
        notes="Sound, order-independent Negation-as-Failure (`sup` W1 base); rejects ground negative cycles fail-loud.",
    ),
    KernelEntry(
        operator="Cl",
        carrier="atom",
        facet="NAF/naive",
        module="epoch_i",
        oracle="closure_naive_naf",
        status="baseline_only",
        claim_bearing=False,
        raises=("EpochIKernelError",),
        laws=(),
        notes="Rule-order-dependent unstratified NAF audit baseline (`claim_bearing=False`, barred from weaves).",
    ),
    KernelEntry(
        operator="Cl",
        carrier="atom",
        facet="relational/partial_magma_uniqueness",
        module="epoch_i",
        oracle="compose_chain_strict_unique",
        teacher="check_partial_magma_associativity",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus(
                "closure",
                "multi_instance",
                "Union over all parenthesizations forms a monotone closure.",
            ),
            LawStatus(
                "associativity",
                "falsified",
                "Per-family law falsified on partial relational tables where (a o b) o c != a o (b o c); "
                "per-instance soundness restored by strict-uniqueness gating.",
            ),
        ),
        notes="Chain-level partial-magma reducer demonstrating witnessed vs. falsified associativity.",
    ),
    KernelEntry(
        operator="Cl",
        carrier="atom",
        facet="relational/graph_closure",
        module="epoch_i",
        oracle="validate_relation_graph",
        teacher="close_relation_graph",
        laws=(
            LawStatus(
                "closure",
                "multi_instance",
                "Monotone set-accumulating graph closure across all associations and inverse completions.",
            ),
            LawStatus(
                "associativity",
                "falsified",
                "Falsified on 1/15 both-defined triples of CANONICAL_RELATIONAL_SYSTEM "
                "((partner o child) o inv-grand = inv-child != inv-affinal); gated by is_strictly_unique and weave P2.",
            ),
        ),
        notes="Full labeled graph closure over CANONICAL_RELATIONAL_SYSTEM with strict-uniqueness gating.",
    ),
    KernelEntry(
        operator="Cl",
        carrier="ordering",
        facet="ordering/transitive_closure",
        module="epoch_i",
        oracle="compare_order_closure",
        teacher="transitive_order_closure",
        raises=("InconsistentOrderError", "EpochIKernelError"),
        laws=(
            LawStatus("closure", "multi_instance", "Transitive closure over acyclic strict-order edges."),
            LawStatus(
                "associativity",
                "multi_instance",
                "Clean positive witness of associativity: gt o gt = gt and lt o lt = lt.",
            ),
        ),
        notes="Strict-order transitive closure providing the clean positive witness of associativity.",
    ),
    KernelEntry(
        operator="Cl",
        carrier="atom",
        facet="weave/dataflow_monotone_v0",
        module="weave",
        oracle="evaluate_fixed_point",
        teacher="evaluate_dataflow",
        raises=("WeaveValidationError", "WeavePortError", "WeaveComponentError", "WeaveCycleError"),
        laws=(
            LawStatus(
                "closure",
                "multi_instance",
                "Union-carrier Knaster-Tarski least fixed point independent of component order; "
                "reduces to single-pass topological dataflow on acyclic port DAGs.",
            ),
        ),
        notes="Compound monotone weave evaluator across horn, relational, and ordering components under P1-P4.",
    ),
    KernelEntry(
        operator="Cl",
        carrier="atom",
        facet="weave/stratified_v1",
        module="weave",
        oracle="evaluate_stratified",
        teacher="weave_strata",
        raises=(
            "WeaveValidationError",
            "WeavePortError",
            "WeaveComponentError",
            "WeaveCycleError",
            "WeaveNonStratifiableError",
        ),
        laws=(
            LawStatus(
                "closure",
                "multi_instance",
                "Cross-kernel stratified bottom-up fixed point over NAF/stratified and grounded iota weaves.",
            ),
        ),
        notes="Interlocked compound weave evaluator; rejects cross-kernel negative cycles fail-loud.",
    ),
    KernelEntry(
        operator="Cl",
        carrier="atom",
        facet="weave/cross_epoch_embodied_v1",
        module="weave",
        oracle="weave_closure",
        raises=(
            "WeaveValidationError",
            "WeavePortError",
            "WeaveComponentError",
            "WeaveCycleError",
            "WeaveNonStratifiableError",
        ),
        laws=(
            LawStatus(
                "closure",
                "cross_family",
                "Heterogeneous cross-epoch port weaves wiring Epoch-I deductive/grounded modules with Epoch-II pointer_action components.",
            ),
            LawStatus(
                "non_monotonicity",
                "cross_family",
                "Stratum-gated evaluation across resource-consuming, current-canceling, and territory-guarded Epoch-II ports.",
            ),
        ),
    ),
    KernelEntry(
        operator="neg",
        carrier="atom",
        facet="polarity/involution",
        module="epoch_i",
        oracle="negate",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus(
                "involution",
                "multi_instance",
                "neg(neg(a)) == a; co-emergent with Cl* when polarity flips propagate through rules.",
            ),
        ),
    ),
    KernelEntry(
        operator="inv",
        carrier="atom",
        facet="relation/orientation_inverse",
        module="epoch_i",
        oracle="invert_relation",
        teacher="compose_relation",
        laws=(
            LawStatus("involution", "cross_family", "inv(inv(R)) == R on binary relations and orderings."),
            LawStatus(
                "anti_automorphism",
                "multi_instance",
                "inv(R o S) == inv(S) o inv(R), distinct from truth-polarity negation.",
            ),
        ),
    ),
    KernelEntry(
        operator="inv",
        carrier="atom",
        facet="relational/total_inverse",
        module="epoch_i",
        oracle="total_inverse",
        laws=(
            LawStatus("involution", "cross_family", "Total involution across the 10-element relational magma."),
            LawStatus(
                "anti_automorphism",
                "multi_instance",
                "inv(a o b) == inv(b) o inv(a) wherever both compositions are defined (4 partiality asymmetries).",
            ),
        ),
    ),
    KernelEntry(
        operator="inv",
        carrier="ordering",
        facet="ordering/inversion",
        module="epoch_i",
        oracle="invert_order",
        laws=(
            LawStatus("involution", "cross_family", "Total orientation reversal on strict-order pairs."),
            LawStatus(
                "anti_automorphism",
                "multi_instance",
                "Closure commutation invert_order(Cl(P)) == Cl(invert_order(P)).",
            ),
        ),
    ),
    KernelEntry(
        operator="nf",
        carrier="entity",
        facet="quotient/equivalence_closure",
        module="epoch_i",
        oracle="normal_form",
        laws=(
            LawStatus(
                "quotient",
                "multi_instance",
                "Idempotent canonical representative selection nf(nf(x)) == nf(x) over merged blocks.",
            ),
        ),
    ),
    KernelEntry(
        operator="pi",
        carrier="projection_key",
        facet="state/coordinate_restriction",
        module="epoch_i",
        oracle="project",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus("projection", "multi_instance", "Idempotent key restriction pi(pi(s, k), k) == pi(s, k)."),
        ),
    ),
    KernelEntry(
        operator="pi",
        carrier="projection_key",
        facet="relational/register_projection",
        module="epoch_i",
        oracle="project_relation",
        laws=(
            LawStatus(
                "projection",
                "multi_instance",
                "Late-bound register-keyed surface projection over canonical meta-relations.",
            ),
        ),
    ),
    KernelEntry(
        operator="match",
        carrier="atom",
        facet="atom/polarity_equivalence",
        module="epoch_i",
        oracle="match_atoms",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus("equivalence", "multi_instance", "Reflexive, symmetric, transitive grounded atom equality."),
        ),
    ),
    KernelEntry(
        operator="compare",
        carrier="ordering",
        facet="qualitative/strict_order",
        module="epoch_i",
        oracle="compare_order_closure",
        raises=("InconsistentOrderError", "EpochIKernelError"),
        laws=(LawStatus("order_relation", "cross_family", "Qualitative gt/lt/unknown strict-order decision."),),
    ),
    KernelEntry(
        operator="compare",
        carrier="ordering",
        facet="qualitative/operand_state_boolean",
        module="epoch_i",
        oracle="compare_order_boolean",
        teacher="qualitative_operand_state",
        raises=("InconsistentOrderError", "EpochIKernelError"),
        laws=(
            LawStatus(
                "order_relation",
                "multi_instance",
                "4-state qualitative morphism (gt, lt, eq, distinct_incomparable) factoring gt/lt/ge/le.",
            ),
        ),
    ),
    KernelEntry(
        operator="compare",
        carrier="quantity",
        facet="quantitative/rational_threshold_q",
        module="epoch_i",
        oracle="compare_values",
        raises=("PointerActionKernelError", "EpochIKernelError"),
        laws=(LawStatus("order_relation", "cross_family", "Exact rational threshold comparison over Q."),),
    ),
    KernelEntry(
        operator="compare",
        carrier="quantity",
        facet="quantitative/named_item_threshold_q",
        module="epoch_i",
        oracle="compare_named_quantity",
        raises=("QuantityKernelError", "PointerActionKernelError"),
        laws=(
            LawStatus(
                "order_relation",
                "multi_instance",
                "Closed finite quantity map comparison against a reference item or exact threshold.",
            ),
        ),
    ),
    KernelEntry(
        operator="disj",
        carrier="branch",
        facet="branch/live_disjunction",
        module="epoch_i",
        oracle="branch_disj",
        teacher="disjunction_exists",
        raises=("EpochIKernelError", "BranchKernelError"),
        laws=(LawStatus("disjunction", "multi_instance", "True iff at least one queried branch remains live."),),
    ),
    KernelEntry(
        operator="disj",
        carrier="branch",
        facet="branch/row_local_option_live",
        module="epoch_i",
        oracle="selected_option_live",
        teacher="live_options",
        raises=("BranchKernelError",),
        laws=(
            LawStatus(
                "disjunction",
                "multi_instance",
                "Selected option resolves to a live branch iff non-eliminated (distinct from addr argmax).",
            ),
        ),
    ),
    KernelEntry(
        operator="sat",
        carrier="constraint_model",
        facet="finite_domain/modal_satisfaction",
        module="epoch_i",
        oracle="finite_sat",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus(
                "satisfaction",
                "multi_instance",
                "Global feasibility and modal (feasible/may/must/count) evaluation over distinct variables.",
            ),
        ),
    ),
    KernelEntry(
        operator="sat",
        carrier="constraint_model",
        facet="schedule/ordered_slot_assignments",
        module="epoch_i",
        oracle="schedule_satisfies",
        teacher="schedule_feasible_assignments",
        raises=("ConstraintKernelError",),
        laws=(
            LawStatus(
                "satisfaction",
                "multi_instance",
                "Injective ordered-slot assignment satisfaction under fixed/forbidden/precedence/non-adjacency constraints.",
            ),
        ),
    ),
    KernelEntry(
        operator="sat",
        carrier="constraint_model",
        facet="selection/finite_subset_models",
        module="epoch_i",
        oracle="selection_satisfies",
        teacher="selection_feasible_models",
        raises=("ConstraintKernelError",),
        laws=(
            LawStatus(
                "satisfaction",
                "multi_instance",
                "Closed finite subset-selection satisfaction under membership, cardinality, and adjacency constraints.",
            ),
        ),
    ),
    KernelEntry(
        operator="addr",
        carrier="index",
        facet="selection/row_local_argmax_q",
        module="epoch_i",
        oracle="argmax_addr",
        raises=("EpochIKernelError", "PointerActionKernelError"),
        laws=(
            LawStatus(
                "argmax_selection",
                "multi_instance",
                "Row-local unique rational argmax selection, robust to dominated distractors.",
            ),
        ),
    ),
    KernelEntry(
        operator="pol",
        carrier="label",
        facet="partition/closed_vs_open",
        module="epoch_i",
        oracle="apply_policy",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus(
                "policy_facet",
                "multi_instance",
                "Output partition convention over a fixed closure without altering derivability.",
            ),
        ),
    ),
    KernelEntry(
        operator="sup",
        carrier="support_state",
        facet="argumentation/grounded_defeat",
        module="epoch_i",
        oracle="defeasible_support",
        teacher="support_transition",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus(
                "non_monotonicity",
                "cross_family",
                "Grounded attack defeat and reinstatement inducing SupportTransition MOVE/HOLD.",
            ),
        ),
    ),
    KernelEntry(
        operator="sup",
        carrier="support_state",
        facet="grounded/stage_trace",
        module="epoch_i",
        oracle="grounded_support_state",
        teacher="grounded_trace",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus(
                "closure",
                "multi_instance",
                "Canonical synchronous iteration S_0 = empty, S_{i+1} = D_G(S_i) to unique grounded least fixed point.",
            ),
            LawStatus(
                "non_monotonicity",
                "multi_instance",
                "Cyclic topology selects W2 replay without forcing undecided; AttackEdit restoration verified.",
            ),
        ),
    ),
    KernelEntry(
        operator="sup",
        carrier="support_state",
        facet="argumentation/w1_w2_stratified_overlap",
        module="epoch_i",
        oracle="verify_w1_w2_overlap",
        teacher="restoration_certificate",
        raises=("EpochIKernelError", "NonStratifiableError"),
        laws=(
            LawStatus(
                "non_monotonicity",
                "cross_family",
                "W1 (NAF/stratified) and W2 (grounded) agree identically on locally stratifiable attack graphs.",
            ),
        ),
    ),
    KernelEntry(
        operator="sup",
        carrier="support_state",
        facet="specificity/antecedent_footprint_override",
        module="epoch_i",
        oracle="specificity_override_query",
        raises=("EpochIKernelError", "ContradictionError"),
        laws=(
            LawStatus(
                "non_monotonicity",
                "multi_instance",
                "Strict antecedent-footprint dominance (S_1 > S_2) overrides opposing general derivations while conserving monotone closure.",
            ),
        ),
    ),
    KernelEntry(
        operator="Cl",
        carrier="atom",
        facet="clause/modus_tollens_and_case_split",
        module="epoch_i",
        oracle="classical_clause_consequence",
        raises=("EpochIKernelError", "ContradictionError"),
        laws=(
            LawStatus(
                "closure",
                "multi_instance",
                "Signed-clause consequence closing forward Horn rules under Modus Tollens and binary disjunctive case-splitting.",
            ),
        ),
    ),
    KernelEntry(
        operator="match",
        carrier="atom",
        facet="term/ground_equational_congruence",
        module="epoch_i",
        oracle="ground_equational_congruence",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus(
                "equivalence",
                "multi_instance",
                "Birkhoff ground equational congruence closure (f(a)=b, g(b)=c |- g(f(a))=c).",
            ),
        ),
    ),
    KernelEntry(
        operator="exists",
        carrier="set",
        facet="set/scoped_nonemptiness",
        module="epoch_i",
        oracle="scoped_exists",
        teacher="scoped_witnesses",
        raises=("SetKernelError",),
        laws=(LawStatus("existence", "multi_instance", "True iff Scope intersect Witnesses is non-empty."),),
    ),
    KernelEntry(
        operator="exists",
        carrier="set",
        facet="relation/quantifier_alternation",
        module="epoch_i",
        oracle="evaluate_quantifier_alternation",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus(
                "existence",
                "multi_instance",
                "Nested finite-domain quantifier alternation (forall_exists vs. exists_forall) with Skolem and counter-Skolem certificates.",
            ),
        ),
    ),
    KernelEntry(
        operator="rho",
        carrier="label",
        facet="surface/injective_readout",
        module="epoch_i",
        oracle="readout_express",
        raises=("EpochIKernelError",),
        laws=(
            LawStatus(
                "readout_expression",
                "multi_instance",
                "Injective non-computing readout homomorphism governed by build_readout_separation.",
            ),
        ),
    ),
    # --- Epoch II: Embodied Pointer, Resource, Circulation, Saddle, and Coarse-Graining Facets ---
    KernelEntry(
        operator="cpl",
        carrier="pointer_pair",
        facet="channel/onsager_casimir_rank_q",
        module="pointer_action",
        oracle="couple_pointers",
        teacher="rank_one_saddle",
        raises=("PointerActionKernelError",),
        laws=(
            LawStatus(
                "bilinear_coupling",
                "cross_family",
                "K = R A^T = S + N orthogonal split, channel-rank bound, and rank-1 Lagrange saddle.",
            ),
        ),
    ),
    KernelEntry(
        operator="cpl",
        carrier="pointer_pair",
        facet="chimera/gl_k_gauge_twins_q",
        module="pointer_action",
        oracle="gauge_twin_chimera",
        raises=("PointerActionKernelError", "SingularMatrixError"),
        laws=(
            LawStatus(
                "bilinear_coupling",
                "multi_instance",
                "Monoculture invariance (G^T r).(G^-1 a) = r.a vs. chimeric skew (G != G^-1) and symmetric sign shift (G = G^-1 != I).",
            ),
        ),
    ),
    KernelEntry(
        operator="cpl",
        carrier="coupling_matrix",
        facet="chiral_ring/hopf_instability_q",
        module="pointer_action",
        oracle="chiral_ring_instability",
        raises=("PointerActionKernelError",),
        laws=(
            LawStatus(
                "bilinear_coupling",
                "multi_instance",
                "3-node cyclic inhibitory ring J = -a I_3 - k C_3 crosses into oscillation iff k > 2a.",
            ),
        ),
    ),
    KernelEntry(
        operator="comm",
        carrier="coupling_matrix",
        facet="operator/lie_and_resolvent_q",
        module="pointer_action",
        oracle="commutator",
        teacher="loop_resolvent",
        raises=("PointerActionKernelError", "SingularMatrixError"),
        laws=(
            LawStatus(
                "noncommutativity",
                "cross_family",
                "Lie bracket [A, B], group holonomy ABA^-1B^-1, and feedback loop resolvent (I - G)^-1.",
            ),
        ),
    ),
    KernelEntry(
        operator="comm",
        carrier="coupling_matrix",
        facet="ensemble/labeled_vs_pooled_q",
        module="pointer_action",
        oracle="pooled_versus_labeled",
        teacher="order_sensitive",
        raises=("PointerActionKernelError",),
        laws=(
            LawStatus(
                "noncommutativity",
                "multi_instance",
                "Actor-matched [A^c, B^c] commutators survive where whole-population pooled brackets cancel.",
            ),
        ),
    ),
    KernelEntry(
        operator="transduce",
        carrier="resource_state",
        facet="cone/prepaid_frame_update_q",
        module="pointer_action",
        oracle="transduce",
        teacher="run_plan",
        raises=("PointerActionKernelError", "TransductionError"),
        laws=(
            LawStatus(
                "frame_conservation",
                "multi_instance",
                "(S \\ Del) U Add (Del <= Pre <= S) gated by pre-paid cone solvency r - c >= 0 prior to + g.",
            ),
        ),
    ),
    KernelEntry(
        operator="flux",
        carrier="path_current",
        facet="graph/kirchhoff_hodge_q",
        module="pointer_action",
        oracle="decompose_path_current",
        teacher="circulation",
        raises=("PointerActionKernelError",),
        laws=(
            LawStatus(
                "kirchhoff_hodge",
                "multi_instance",
                "Non-zero edge support split into traffic, gradient flow, acyclic transport, and J^+ > 0 cycle livelocks.",
            ),
        ),
    ),
    KernelEntry(
        operator="quad",
        carrier="pointer_pair",
        facet="sym2/midpoint_homophily_q",
        module="pointer_action",
        oracle="homophily_energy",
        teacher="population_pair_energy",
        raises=("PointerActionKernelError",),
        laws=(
            LawStatus(
                "quadratic_form",
                "multi_instance",
                "Q = D^T H(M) D = <vech(H(M)), sym2(D)> separating homophily/heterophily at fixed mean M.",
            ),
        ),
    ),
    KernelEntry(
        operator="saddle",
        carrier="game_tree",
        facet="minimax/tree_duality_q",
        module="pointer_action",
        oracle="minimax",
        teacher="alphabeta",
        raises=("PointerActionKernelError",),
        laws=(LawStatus("minimax_duality", "multi_instance", "Exact rational tree minimax == alpha-beta pruning."),),
    ),
    KernelEntry(
        operator="saddle",
        carrier="coupling_matrix",
        facet="minimax/zero_sum_simplex_q",
        module="pointer_action",
        oracle="zero_sum_matrix_value",
        teacher="bilinear_game_field_split",
        raises=("PointerActionKernelError",),
        laws=(LawStatus("minimax_duality", "multi_instance", "Exact rational von Neumann simplex saddle value."),),
    ),
    KernelEntry(
        operator="saddle",
        carrier="game_tree",
        facet="minimax/observation_quotient_q",
        module="pointer_action",
        oracle="observation_maximin",
        raises=("PointerActionKernelError",),
        laws=(
            LawStatus(
                "minimax_duality",
                "multi_instance",
                "Coarse observation quotient degrades maximin value monotonically (pure and mixed simplex).",
            ),
        ),
    ),
    KernelEntry(
        operator="saddle",
        carrier="coupling_matrix",
        facet="desirability/linear_bellman_q",
        module="pointer_action",
        oracle="compose_desirability",
        teacher="team_coupling_bellman_defect",
        raises=("PointerActionKernelError", "SingularMatrixError"),
        laws=(
            LawStatus(
                "minimax_duality",
                "multi_instance",
                "Single-agent Todorov linear desirability superposition vs. coupled-team Bellman defect.",
            ),
        ),
    ),
    KernelEntry(
        operator="saddle",
        carrier="game_tree",
        facet="coalition/guarded_or_rescue_u32",
        module="pointer_action",
        oracle="guarded_or_rescue",
        teacher="borromean_trios",
        raises=("PointerActionKernelError",),
        laws=(
            LawStatus(
                "coalition_obstruction",
                "multi_instance",
                "Borromean meet-deadlock rescued iff 4-clause territory-guarded OR holds (w_a <= m_a, w_a <= p_a, disjoint guards, active union == U).",
            ),
        ),
    ),
    KernelEntry(
        operator="cgr",
        carrier="scale_morphism",
        facet="intertwiner/defect_split_and_krylov_q",
        module="pointer_action",
        oracle="defect_decomposition",
        teacher="complete_lumpable_projection",
        raises=("PointerActionKernelError", "SingularMatrixError"),
        laws=(
            LawStatus(
                "intertwining_lumpability",
                "cross_family",
                "Pi Phi - Phi' Pi = (Pi Phi Lambda - Phi') Pi + Pi Phi (I - Lambda Pi) and Krylov subspace completion.",
            ),
        ),
    ),
    KernelEntry(
        operator="cgr",
        carrier="scale_morphism",
        facet="intertwiner/multiscale_telescope_q",
        module="pointer_action",
        oracle="multiscale_defect_telescope",
        teacher="coarsest_lumpable_refinement",
        raises=("PointerActionKernelError",),
        laws=(
            LawStatus(
                "intertwining_lumpability",
                "multi_instance",
                "m-stage renormalization defect telescoping D_{0->m} = sum_s Pi_{s+1->m} D_{s->s+1} Pi_{0->s}.",
            ),
        ),
    ),
    KernelEntry(
        operator="cgr",
        carrier="scale_morphism",
        facet="intertwiner/covariance_clumping_q",
        module="pointer_action",
        oracle="clumping_covariance",
        raises=("PointerActionKernelError",),
        laws=(
            LawStatus(
                "intertwining_lumpability",
                "multi_instance",
                "Quadratic coarse-graining variance trace E[x^T M x] - mu^T M mu = Tr(M Sigma).",
            ),
        ),
    ),
    KernelEntry(
        operator="cgr",
        carrier="scale_morphism",
        facet="intertwiner/approximate_lumpability_bound_q",
        module="pointer_action",
        oracle="approximate_lumpability_horizon_bound",
        teacher="certify_perturbation_margin",
        raises=("PointerActionKernelError",),
        laws=(
            LawStatus(
                "intertwining_lumpability",
                "multi_instance",
                "Quantitative l_inf horizon error bound ||Pi Phi^T - (Phi')^T Pi||_inf <= T * eps for non-expansive dynamics.",
            ),
        ),
    ),
)

CANONICAL_OPERATOR_LAW_FORMS: dict[str, tuple[str, ...]] = {
    "Cl": ("closure",),
    "neg": ("involution",),
    "inv": ("involution", "anti_automorphism"),
    "nf": ("quotient",),
    "pi": ("projection",),
    "match": ("equivalence",),
    "compare": ("order_relation",),
    "disj": ("disjunction",),
    "sat": ("satisfaction",),
    "addr": ("argmax_selection",),
    "pol": ("policy_facet",),
    "sup": ("non_monotonicity",),
    "exists": ("existence",),
    "rho": ("readout_expression",),
    "cpl": ("bilinear_coupling",),
    "comm": ("noncommutativity",),
    "transduce": ("frame_conservation",),
    "flux": ("kirchhoff_hodge",),
    "quad": ("quadratic_form",),
    "saddle": ("minimax_duality", "coalition_obstruction"),
    "cgr": ("intertwining_lumpability",),
}


def verify_law_form_fiber_bundle(
    entries: tuple[KernelEntry, ...] | None = None,
) -> dict[str, tuple[str, ...]]:
    """Verify the surjective fiber invariant `Facet ->> Operator ->> LawForm`:
    1. Every canonical operator has non-empty claim-bearing facet fiber;
    2. For each operator `op`, the union of witnessed law forms across its claim-bearing
       facets covers `100%` of `CANONICAL_OPERATOR_LAW_FORMS[op]`;
    3. No facet falsifies any law form declared as required by its owning operator."""

    rows = REGISTRY if entries is None else entries
    witnessed_by_op: dict[str, set[str]] = {op: set() for op in CANONICAL_OPERATOR_LAW_FORMS}
    falsified_by_op: dict[str, set[str]] = {op: set() for op in CANONICAL_OPERATOR_LAW_FORMS}

    for entry in rows:
        if not entry.claim_bearing:
            continue
        for law in entry.laws:
            if law.support == "falsified":
                falsified_by_op.setdefault(entry.operator, set()).add(law.law_form)
            else:
                witnessed_by_op.setdefault(entry.operator, set()).add(law.law_form)

    for op, req_forms in CANONICAL_OPERATOR_LAW_FORMS.items():
        req_set = set(req_forms)
        wit_set = witnessed_by_op.get(op, set())
        fals_set = falsified_by_op.get(op, set())
        missing = sorted(req_set - wit_set)
        if missing:
            raise RegistryError(
                f"Operator {op!r} facet fiber fails to witness required law_form(s): {missing}"
            )
        collision = sorted(req_set & fals_set)
        if collision:
            raise RegistryError(
                f"Operator {op!r} declares required law_form(s) {collision} that are falsified in its fiber"
            )
    return {op: tuple(sorted(lws)) for op, lws in witnessed_by_op.items()}

NON_ORACLE_MODULES: dict[str, str] = {
    "registry": "executable (operator, carrier, facet) registry and validator",
    "cells": "discernment-grid deriver and constructive impostor-separation verifier",
    "extension_calculus": "semantic dependency posets, presheaf extension fibers, and operator lattice deriver",
    "transduction": "D o N_theta operational-equivalence router, 6-stage intake cascade, and developmental schedule verifier",
}


def _load_sorts_defs() -> dict[str, Any]:
    return json.loads(_SORTS_PATH.read_text(encoding="utf-8"))["$defs"]


def lookup(
    operator: str | None = None,
    carrier: str | None = None,
    facet: str | None = None,
    *,
    claim_bearing_only: bool = False,
) -> tuple[KernelEntry, ...]:
    """Return all `KernelEntry` rows matching the supplied `(operator, carrier, facet)` coordinates."""

    out: list[KernelEntry] = []
    for entry in REGISTRY:
        if operator is not None and entry.operator != operator:
            continue
        if carrier is not None and entry.carrier != carrier:
            continue
        if facet is not None and entry.facet != facet:
            continue
        if claim_bearing_only and not entry.claim_bearing:
            continue
        out.append(entry)
    return tuple(out)


def resolve(
    entry_or_operator: KernelEntry | str,
    carrier: str | None = None,
    facet: str | None = None,
) -> tuple[Callable[..., Any], Callable[..., Any] | None]:
    """Resolve a `KernelEntry` or `(operator, carrier, facet)` coordinate to `(oracle, teacher_or_None)`."""

    if isinstance(entry_or_operator, KernelEntry):
        entry = entry_or_operator
    else:
        matches = lookup(entry_or_operator, carrier=carrier, facet=facet)
        if len(matches) != 1:
            raise RegistryError(
                f"Expected unique registry entry for {(entry_or_operator, carrier, facet)!r}, found {len(matches)}"
            )
        entry = matches[0]
    mod = importlib.import_module("." + entry.module, package=__package__)
    oracle = getattr(mod, entry.oracle)
    teacher = getattr(mod, entry.teacher) if entry.teacher else None
    return oracle, teacher


def validate_registry() -> tuple[KernelEntry, ...]:
    """Fail-loud validation of `sorts.json` membership, facet uniqueness, operator coverage, and callable resolution."""

    defs = _load_sorts_defs()
    operators = set(defs["operator"]["enum"])
    carriers = set(defs["value_type"]["enum"])
    law_forms = set(defs["law_form"]["enum"])
    strengths = set(defs["support_strength"]["enum"])

    seen: set[tuple[str, str, str]] = set()
    covered_operators: set[str] = set()
    registered_modules: set[str] = set()

    for entry in REGISTRY:
        if entry.status not in VALID_STATUS:
            raise RegistryError(f"{entry.key}: unknown status {entry.status!r}")
        if entry.operator not in operators:
            raise RegistryError(f"{entry.key}: operator {entry.operator!r} absent from sorts.json")
        if entry.carrier not in carriers:
            raise RegistryError(f"{entry.key}: carrier {entry.carrier!r} absent from sorts.json")
        if not entry.facet or "/" not in entry.facet:
            raise RegistryError(f"{entry.key}: mandatory namespace/facet key required")
        if entry.key in seen:
            raise RegistryError(f"Duplicate registry key {entry.key}")
        seen.add(entry.key)
        if entry.claim_bearing:
            covered_operators.add(entry.operator)
        registered_modules.add(entry.module)

        if entry.claim_bearing and not entry.laws:
            raise RegistryError(f"{entry.key}: claim-bearing entry must declare at least one LawStatus")
        for law in entry.laws:
            if law.law_form not in law_forms:
                raise RegistryError(f"{entry.key}: unknown law_form {law.law_form!r}")
            if law.support not in strengths:
                raise RegistryError(f"{entry.key}: unknown support_strength {law.support!r}")

        try:
            mod = importlib.import_module("." + entry.module, package=__package__)
        except ImportError as exc:
            raise RegistryError(f"{entry.key}: module {entry.module!r} failed to import: {exc}") from exc

        for attr in (entry.oracle, entry.teacher):
            if attr is not None and not hasattr(mod, attr):
                raise RegistryError(f"{entry.key}: {entry.module}.{attr} does not exist")
        for exc_name in entry.raises:
            if not hasattr(mod, exc_name) and not hasattr(builtins, exc_name):
                raise RegistryError(f"{entry.key}: exception {exc_name!r} not found")

    missing_ops = operators - covered_operators
    if missing_ops:
        raise RegistryError(f"Operators in sorts.json missing from claim-bearing REGISTRY: {sorted(missing_ops)}")
    if set(CANONICAL_OPERATOR_LAW_FORMS) != operators:
        raise RegistryError("CANONICAL_OPERATOR_LAW_FORMS keys disagree with sorts.json operators")
    verify_law_form_fiber_bundle(REGISTRY)

    here = Path(__file__).resolve().parent
    for py_file in sorted(here.glob("*.py")):
        stem = py_file.stem
        if stem.startswith("_"):
            continue
        if stem not in registered_modules and stem not in NON_ORACLE_MODULES:
            raise RegistryError(f"Unregistered module {stem!r} in qsd/")
    return REGISTRY


validate_registry()
