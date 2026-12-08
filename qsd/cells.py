# Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
# Licensed under the BSD 3-Clause License with Explicit Patent Reservation (no patent license granted); see ../LICENSE.

"""Mechanical Completeness Invariant kernel — derived discernment grids, invariances & impostor separation.

In Quantitative Symbolic Dynamics (`QSD`), an evaluation surface's discernment
vocabulary is mechanically *derived* from the governing operator laws rather
than hand-authored. Operator laws induce three complementary mathematical
obligations:

1. **Positive Contrast Axes (`OPERATOR_AXES`, `CONTEXTUAL_AXES`):** Law-induced
   coordinates whose Cartesian product across the composition-depth band defines
   the minimum cell grid (`derive_grid`).
2. **Same-Answer Invariance Obligations (`INVARIANCE_OBLIGATIONS`):** Algebraic
   symmetries, idempotences, and conservation identities (`Cl(Cl(S)) = Cl(S)`,
   `neg(neg(a)) = a`, `inv(inv(R)) = R`, `nf(nf(x)) = nf(x)`, `pi o pi = pi`,
   injective readout preservation, `GL_k` monoculture twin invariance, Onsager-Casimir
   Frobenius orthogonality, similarity conjugation covariance, bystander frame
   conservation, potential/zero-edge gauge invariance, pair-swap symmetry,
   alpha-beta pruning invariance, Todorov desirability superposition, lumpable
   section invariance, and multiscale defect telescoping) under which the
   evaluated verdict must NOT move (`derive_invariance_obligations`).
3. **Typed Endpoint-Relation Obligations (`RELATION_OBLIGATIONS`):** Structural
   transitions such as `SupportTransition` on defeasible support graphs (`sup`)
   whose endpoints jointly determine `MOVE` or `HOLD` (`derive_relation_obligations`).

Completeness is verified constructively relative to the single-axis and
symmetry-breaking impostor class via `verify_registry_necessity_and_impostor_separation()`:
for every canonical operator (`21/21`), every registered contrast axis, and every
registered invariance or relation obligation, removing that single obligation
admits an explicit executable impostor `O_tilde != O` that satisfies all remaining
obligations for `O` and is immediately refuted when that obligation is retained.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product as _product
from pathlib import Path
from typing import Any, Callable, Iterable

_SORTS_PATH = Path(__file__).with_name("sorts.json")


def load_canonical_sorts() -> dict[str, Any]:
    """Load the closed `sorts.json` schema dictionary."""

    return json.loads(_SORTS_PATH.read_text(encoding="utf-8"))


class UnderivableScopeError(ValueError):
    """Raised when an operator scope cannot be mechanically derived into a complete grid."""


@dataclass(frozen=True)
class ContrastAxis:
    """A law-induced positive discernment coordinate."""

    name: str
    values: tuple[str, ...]
    operator: str
    law_id: str
    law: str


@dataclass(frozen=True)
class InvarianceLawClause:
    """An algebraic law clause inducing a same-answer invariance obligation."""

    operator: str
    law_id: str
    law_form: str
    citation: str


@dataclass(frozen=True)
class InvarianceObligation:
    """A law-induced same-answer invariance obligation."""

    operator: str
    law_id: str
    law_form: str
    certificate: str
    invariant: str
    reference_module: str


@dataclass(frozen=True)
class RelationLawClause:
    """A law clause whose witness is a typed relation between two evaluated endpoints."""

    operator: str
    law_id: str
    law_form: str
    citation: str


@dataclass(frozen=True)
class RelationObligation:
    """A typed structural transformation and its kernel-derived endpoint relation."""

    operator: str
    law_id: str
    law_form: str
    relation_type: str
    transformation: str
    endpoint_carrier: str
    endpoint_values: tuple[str, ...]
    relation_values: tuple[str, ...]
    citation: str


# ---------------------------------------------------------------------------
# Epoch-I & Epoch-II Contrast Axes (1-to-1 with sorts.json#/defs/factor)
# ---------------------------------------------------------------------------

POLARITY = ContrastAxis(
    name="polarity",
    values=("pos", "neg"),
    operator="neg",
    law_id="neg_polarity_contrast_law",
    law="neg: polarity involution (neg o neg = id); flipping consequent or query polarity flips supported truth.",
)

CLOSURE_SUPPORT = ContrastAxis(
    name="closure_support",
    values=("present", "absent"),
    operator="Cl",
    law_id="cl_support_path_contrast_law",
    law="Cl: least fixed point of rule application; membership requires an active derivation path vs. non-derivation.",
)
SUPPORT = CLOSURE_SUPPORT

MATCH_SUPPORT = ContrastAxis(
    name="match_support",
    values=("present", "absent"),
    operator="match",
    law_id="match_support_witness_contrast_law",
    law="match: polarity-sensitive atom equivalence determines generation-zero witness presence vs. absence.",
)

EQUIVALENCE_STATUS = ContrastAxis(
    name="equivalence_status",
    values=("merged_equivalent", "unmerged_distinct"),
    operator="nf",
    law_id="nf_equivalence_status_contrast_law",
    law="nf: elements in a shared equivalence component collapse to one canonical representative while distinct classes stay separate.",
)

QUANTIFIER_SCOPE = ContrastAxis(
    name="quantifier_scope",
    values=("full_scope", "restricted_scope"),
    operator="exists",
    law_id="exists_scope_contrast_law",
    law="exists: witness evaluation against full vs. restricted finite scope.",
)

WITNESS_CARDINALITY = ContrastAxis(
    name="witness_cardinality",
    values=("zero", "one", "many"),
    operator="exists",
    law_id="exists_witness_cardinality_contrast_law",
    law="exists: scoped witness cardinality across zero, singleton, and multi-witness regimes.",
)

CARRIER_KIND = ContrastAxis(
    name="carrier_kind",
    values=("ordering", "quantity"),
    operator="compare",
    law_id="compare_carrier_kind_contrast_law",
    law="compare: qualitative transitive ordering vs. exact rational quantity comparison.",
)

COMPARISON_DIRECTION = ContrastAxis(
    name="comparison_direction",
    values=("gt", "lt", "ge", "le"),
    operator="compare",
    law_id="compare_direction_contrast_law",
    law="compare: queried direction and strictness ('gt', 'lt', 'ge', 'le').",
)

COMPARISON_THRESHOLD = ContrastAxis(
    name="comparison_threshold",
    values=("reference_item", "fixed_threshold"),
    operator="compare",
    law_id="compare_threshold_contrast_law",
    law="compare: comparison against a peer reference item vs. a fixed rational threshold.",
)

BRANCH_CARDINALITY = ContrastAxis(
    name="branch_cardinality",
    values=("zero", "one", "many"),
    operator="disj",
    law_id="disj_branch_cardinality_contrast_law",
    law="disj: live branch cardinality over closed finite branch sets.",
)

DISJUNCT_ROLE = ContrastAxis(
    name="disjunct_role",
    values=("licensed", "excluded", "unresolved"),
    operator="disj",
    law_id="disj_role_contrast_law",
    law="disj: whether a live branch licenses, excludes, or leaves unresolved the queried claim.",
)

CONSTRAINT_KIND = ContrastAxis(
    name="constraint_kind",
    values=("membership", "exclusion", "ordering", "adjacency", "cardinality"),
    operator="sat",
    law_id="sat_constraint_kind_contrast_law",
    law="sat: simultaneous finite constraint families over closed domains.",
)

QUERY_MODALITY = ContrastAxis(
    name="query_modality",
    values=("feasible", "may", "must", "count"),
    operator="sat",
    law_id="sat_query_modality_contrast_law",
    law="sat: modal query across model feasibility, possibility, necessity, and exact count.",
)

FEASIBLE_ASSIGNMENT_CARDINALITY = ContrastAxis(
    name="feasible_assignment_cardinality",
    values=("zero", "one", "many"),
    operator="sat",
    law_id="sat_feasible_cardinality_contrast_law",
    law="sat: cardinality of satisfying assignments across zero, unique, and multiple models.",
)

FEASIBLE_ASSIGNMENT_SPACE = ContrastAxis(
    name="feasible_assignment_space",
    values=("ordered_assignment", "set_selection"),
    operator="sat",
    law_id="sat_assignment_space_contrast_law",
    law="sat: ordered tuple assignment vs. finite subset selection carrier.",
)

INV_MODE = ContrastAxis(
    name="inv_mode",
    values=("forward_pure", "reverse_completion", "anti_automorphism"),
    operator="inv",
    law_id="inv_orientation_mode_contrast_law",
    law="inv: orientation involution and composition anti-automorphism inv(R o S) = inv(S) o inv(R).",
)

POLICY_PARTITION = ContrastAxis(
    name="policy_partition",
    values=("closed_binary", "open_ternary"),
    operator="pol",
    law_id="pol_partition_contrast_law",
    law="pol: closed binary vs. open ternary partition convention over a fixed deductive closure.",
)

PROJECTION_COORD = ContrastAxis(
    name="projection_coord",
    values=("coord_0", "coord_1"),
    operator="pi",
    law_id="pi_projection_coord_contrast_law",
    law="pi: idempotent indexical coordinate projection selecting a typed state component.",
)

CANDIDATE_INDEX = ContrastAxis(
    name="candidate_index",
    values=("idx_0", "idx_1"),
    operator="addr",
    law_id="addr_candidate_index_contrast_law",
    law="addr: row-local unique argmax candidate index selection over a finite tuple.",
)

CHANNEL_RANK_FEASIBILITY = ContrastAxis(
    name="channel_rank_feasibility",
    values=("feasible", "infeasible"),
    operator="cpl",
    law_id="cpl_channel_rank_feasibility_contrast_law",
    law="cpl: bilinear coupling K = R A^T is realizable within channel bound k iff rank(K) <= k.",
)

CHIRAL_RING_REGIME = ContrastAxis(
    name="chiral_ring_regime",
    values=("damped_subthreshold", "hopf_oscillatory", "symmetric_nonoscillatory"),
    operator="cpl",
    law_id="cpl_chiral_ring_hopf_contrast_law",
    law="cpl: 3-node cyclic inhibitory ring is damped for k < 2a, Hopf-unstable for k > 2a, and non-oscillatory when symmetric.",
)

CHIMERA_GAUGE_REGIME = ContrastAxis(
    name="chimera_gauge_regime",
    values=("involutive_skew_zero", "noninvolutive_chimera_skew"),
    operator="cpl",
    law_id="cpl_chimera_gauge_skew_contrast_law",
    law="cpl: mixed pair (u, u~) under G in GL_k(Q) has zero antisymmetric cross-coupling for all (r, a) iff G = G^-1.",
)

CHIMERA_SYMMETRIC_SHIFT_REGIME = ContrastAxis(
    name="chimera_symmetric_shift_regime",
    values=("identity_unchanged", "involutive_sign_reversed"),
    operator="cpl",
    law_id="cpl_chimera_symmetric_shift_contrast_law",
    law="cpl: involutive G = G^-1 != I (e.g. G = -I on (1, 1) vs (-1, -1)) preserves monoculture +1 and zero skew yet reverses symmetric coupling to -1.",
)

COMPOSITION_COMMUTATIVITY = ContrastAxis(
    name="composition_commutativity",
    values=("commuting", "order_sensitive"),
    operator="comm",
    law_id="comm_composition_commutativity_contrast_law",
    law="comm: composed operators either commute ([A, B] == 0) or exhibit order-sensitive holonomy.",
)

CONE_PAYMENT_FEASIBILITY = ContrastAxis(
    name="cone_payment_feasibility",
    values=("solvent", "pre_gain_breach"),
    operator="transduce",
    law_id="transduce_cone_payment_contrast_law",
    law="transduce: frame-safe consuming transitions require pre-paid cone solvency r - c >= 0 prior to gain g.",
)

PATH_CURRENT_REGIME = ContrastAxis(
    name="path_current_regime",
    values=(
        "rest",
        "productive",
        "regressive",
        "reciprocal_churn",
        "unproductive_transport",
        "cyclic_livelock",
    ),
    operator="flux",
    law_id="flux_path_current_regime_contrast_law",
    law="flux: transition flows partition into rest, productive, regressive, reciprocal churn, acyclic transport, and cyclic livelock.",
)
ZERO_PROGRESS_REGIME = PATH_CURRENT_REGIME

HESSIAN_PAIR_POLARITY = ContrastAxis(
    name="hessian_pair_polarity",
    values=("assortative", "neutral", "disassortative"),
    operator="quad",
    law_id="quad_hessian_polarity_contrast_law",
    law="quad: at fixed midpoint M = (x_i + x_j)/2, Q = D^T H(M) D separates assortative, neutral, and disassortative pairs.",
)

EQUILIBRIUM_REGIME = ContrastAxis(
    name="equilibrium_regime",
    values=("pure_saddle", "mixed_simplex", "quotient_degraded"),
    operator="saddle",
    law_id="saddle_equilibrium_regime_contrast_law",
    law="saddle: minimax games partition across pure saddle points, mixed simplex equilibria, and coarse observation quotients.",
)

GUARDED_OR_RESCUE_REGIME = ContrastAxis(
    name="guarded_or_rescue_regime",
    values=("borromean_meet_deadlock", "guarded_or_rescued", "incompetent_or_leaking_blocked"),
    operator="saddle",
    law_id="saddle_guarded_or_rescue_contrast_law",
    law="saddle: Borromean meet-deadlock is rescued iff territory-guarded OR covers all bits competently without cross-actor leaks.",
)

TEAM_BELLMAN_REGIME = ContrastAxis(
    name="team_bellman_regime",
    values=("single_agent_superposable", "team_coupled_defect"),
    operator="saddle",
    law_id="saddle_team_bellman_defect_contrast_law",
    law="saddle: single-agent desirability superposes linearly with zero residual whereas partner kernel perturbation induces team Bellman defect.",
)

FIBRE_DISPERSION_REGIME = ContrastAxis(
    name="fibre_dispersion_regime",
    values=("lumpable", "dispersive"),
    operator="cgr",
    law_id="cgr_fibre_dispersion_contrast_law",
    law="cgr: micro dynamics is lumpable through Pi iff intra-fibre dispersion Pi Phi (I - Lambda Pi) vanishes.",
)

MACRO_BIAS_REGIME = ContrastAxis(
    name="macro_bias_regime",
    values=("unbiased_induced", "biased_closure"),
    operator="cgr",
    law_id="cgr_macro_bias_contrast_law",
    law="cgr: right-factored macro bias (Pi Phi Lambda - Phi') Pi vanishes iff Phi' equals the induced macro law Pi Phi Lambda.",
)

COVARIANCE_CLUMPING_REGIME = ContrastAxis(
    name="covariance_clumping_regime",
    values=("zero_covariance", "clumping_shifted"),
    operator="cgr",
    law_id="cgr_covariance_clumping_contrast_law",
    law="cgr: ensemble quadratic expectation E[x^T M x] - mu^T M mu equals Tr(M Sigma), shifting mean-field laws under clumping.",
)


OPERATOR_AXES: dict[str, tuple[ContrastAxis, ...] | None] = {
    "Cl": (CLOSURE_SUPPORT,),
    "neg": (POLARITY,),
    "match": (MATCH_SUPPORT,),
    "rho": (),
    "sup": (),
    "exists": (QUANTIFIER_SCOPE, WITNESS_CARDINALITY),
    "compare": (CARRIER_KIND, COMPARISON_DIRECTION, COMPARISON_THRESHOLD),
    "disj": (BRANCH_CARDINALITY, DISJUNCT_ROLE),
    "sat": (
        CONSTRAINT_KIND,
        QUERY_MODALITY,
        FEASIBLE_ASSIGNMENT_CARDINALITY,
        FEASIBLE_ASSIGNMENT_SPACE,
    ),
    "inv": (INV_MODE,),
    "pol": (POLICY_PARTITION,),
    "pi": (PROJECTION_COORD,),
    "nf": (EQUIVALENCE_STATUS,),
    "addr": (CANDIDATE_INDEX,),
    "cpl": (
        CHANNEL_RANK_FEASIBILITY,
        CHIRAL_RING_REGIME,
        CHIMERA_GAUGE_REGIME,
        CHIMERA_SYMMETRIC_SHIFT_REGIME,
    ),
    "comm": (COMPOSITION_COMMUTATIVITY,),
    "transduce": (CONE_PAYMENT_FEASIBILITY,),
    "flux": (PATH_CURRENT_REGIME,),
    "quad": (HESSIAN_PAIR_POLARITY,),
    "saddle": (EQUILIBRIUM_REGIME, GUARDED_OR_RESCUE_REGIME, TEAM_BELLMAN_REGIME),
    "cgr": (FIBRE_DISPERSION_REGIME, MACRO_BIAS_REGIME, COVARIANCE_CLUMPING_REGIME),
}

CONTEXTUAL_AXES: tuple[tuple[frozenset[str], tuple[ContrastAxis, ...]], ...] = (
    (frozenset({"addr", "pol"}), (CANDIDATE_INDEX,)),
)


# ---------------------------------------------------------------------------
# Law Forms, Invariance Obligations & Relation Obligations
# ---------------------------------------------------------------------------

OPERATOR_LAW_FORMS: dict[str, tuple[str, ...]] = {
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

RELATION_INDUCING_LAW_FORMS = frozenset({"non_monotonicity"})

RELATION_LAW_CLAUSES: tuple[RelationLawClause, ...] = (
    RelationLawClause(
        operator="sup",
        law_id="sup_non_monotonicity_support_transition_law",
        law_form="non_monotonicity",
        citation="docs/OPERATOR_ALGEBRA.md: sup is non-monotone under attack-edge addition/removal and reinstatement (SupportTransition).",
    ),
)

RELATION_OBLIGATIONS: tuple[RelationObligation, ...] = (
    RelationObligation(
        operator="sup",
        law_id="sup_non_monotonicity_support_transition_law",
        law_form="non_monotonicity",
        relation_type="SupportTransition",
        transformation="single_fixed_vertex_attack_edge_insert_or_delete",
        endpoint_carrier="support_state",
        endpoint_values=("supported", "undermined", "undecided"),
        relation_values=("HOLD", "MOVE"),
        citation="docs/OPERATOR_ALGEBRA.md (Epoch I, sup) & qsd/epoch_i.py::support_transition",
    ),
)

INVARIANCE_INDUCING_LAW_FORMS = frozenset(
    {
        "closure",
        "involution",
        "anti_automorphism",
        "quotient",
        "projection",
        "equivalence",
        "argmax_selection",
        "readout_expression",
        "bilinear_coupling",
        "noncommutativity",
        "frame_conservation",
        "kirchhoff_hodge",
        "quadratic_form",
        "minimax_duality",
        "intertwining_lumpability",
    }
)

INVARIANCE_LAW_CLAUSES: tuple[InvarianceLawClause, ...] = (
    InvarianceLawClause(
        operator="Cl",
        law_id="closure_inert_context_law",
        law_form="closure",
        citation="docs/OPERATOR_ALGEBRA.md: Cl is extensive and monotone; closure-inert context preserves query support.",
    ),
    InvarianceLawClause(
        operator="Cl",
        law_id="closure_idempotence_law",
        law_form="closure",
        citation="docs/OPERATOR_ALGEBRA.md: Cl is idempotent (Cl(Cl(S)) = Cl(S)).",
    ),
    InvarianceLawClause(
        operator="Cl",
        law_id="closure_premise_order_law",
        law_form="closure",
        citation="docs/OPERATOR_ALGEBRA.md: least fixed point Cl(F, R) is invariant to premise presentation order.",
    ),
    InvarianceLawClause(
        operator="neg",
        law_id="neg_involution_law",
        law_form="involution",
        citation="docs/OPERATOR_ALGEBRA.md: neg is an involution (neg(neg(a)) = a).",
    ),
    InvarianceLawClause(
        operator="inv",
        law_id="inverse_involution_law",
        law_form="involution",
        citation="docs/OPERATOR_ALGEBRA.md: inv is an involution (inv(inv(R)) = R).",
    ),
    InvarianceLawClause(
        operator="inv",
        law_id="anti_automorphism_law",
        law_form="anti_automorphism",
        citation="docs/OPERATOR_ALGEBRA.md: inv(R o S) = inv(S) o inv(R).",
    ),
    InvarianceLawClause(
        operator="nf",
        law_id="quotient_idempotence_law",
        law_form="quotient",
        citation="docs/OPERATOR_ALGEBRA.md: nf is an idempotent quotient over equivalence closure (nf(nf(x)) = nf(x)).",
    ),
    InvarianceLawClause(
        operator="pi",
        law_id="projection_idempotence_law",
        law_form="projection",
        citation="docs/OPERATOR_ALGEBRA.md: pi is an idempotent projection (pi o pi = pi).",
    ),
    InvarianceLawClause(
        operator="match",
        law_id="match_equivalence_law",
        law_form="equivalence",
        citation="docs/OPERATOR_ALGEBRA.md: match is reflexive, symmetric, and transitive on grounded atoms.",
    ),
    InvarianceLawClause(
        operator="addr",
        law_id="addr_selection_robustness_law",
        law_form="argmax_selection",
        citation="docs/OPERATOR_ALGEBRA.md: row-local argmax selection is invariant to dominated distractors.",
    ),
    InvarianceLawClause(
        operator="rho",
        law_id="rho_injective_homomorphism_law",
        law_form="readout_expression",
        citation="docs/OPERATOR_ALGEBRA.md: rho is an injective non-computing readout homomorphism (rho(g1) = rho(g2) <=> g1 = g2).",
    ),
    InvarianceLawClause(
        operator="cpl",
        law_id="cpl_monoculture_gauge_invariance_law",
        law_form="bilinear_coupling",
        citation="docs/OPERATOR_ALGEBRA.md: monoculture self-coupling K_u~u~ = K_uu holds under (G^T r, G^-1 a).",
    ),
    InvarianceLawClause(
        operator="cpl",
        law_id="cpl_onsager_casimir_orthogonality_law",
        law_form="bilinear_coupling",
        citation="docs/OPERATOR_ALGEBRA.md: K = S + N satisfies Frobenius orthogonality Tr(S^T N) = 0 and rank-1 det(S|span) <= 0.",
    ),
    InvarianceLawClause(
        operator="comm",
        law_id="comm_similarity_conjugation_law",
        law_form="noncommutativity",
        citation="docs/OPERATOR_ALGEBRA.md: commutators and holonomy are covariant under invertible basis change.",
    ),
    InvarianceLawClause(
        operator="transduce",
        law_id="transduce_frame_bystander_law",
        law_form="frame_conservation",
        citation="docs/OPERATOR_ALGEBRA.md: frame safety Del <= Pre leaves bystander atoms disjoint from Pre U Add invariant.",
    ),
    InvarianceLawClause(
        operator="flux",
        law_id="flux_potential_gauge_law",
        law_form="kirchhoff_hodge",
        citation="docs/OPERATOR_ALGEBRA.md: zero-count edge padding and ground-potential shifts leave Hodge currents and regime invariant.",
    ),
    InvarianceLawClause(
        operator="quad",
        law_id="quad_pair_swap_symmetry_law",
        law_form="quadratic_form",
        citation="docs/OPERATOR_ALGEBRA.md: swapping (x_i, x_j) <-> (x_j, x_i) preserves M, Sym^2(D), and Q = D^T H(M) D.",
    ),
    InvarianceLawClause(
        operator="saddle",
        law_id="saddle_alphabeta_pruning_law",
        law_form="minimax_duality",
        citation="docs/OPERATOR_ALGEBRA.md: alpha-beta pruning preserves exact rational minimax game value.",
    ),
    InvarianceLawClause(
        operator="saddle",
        law_id="saddle_desirability_superposition_law",
        law_form="minimax_duality",
        citation="docs/OPERATOR_ALGEBRA.md: under passive kernel P, linear desirability superposition satisfies Bellman zero residual.",
    ),
    InvarianceLawClause(
        operator="cgr",
        law_id="cgr_lumpable_section_law",
        law_form="intertwining_lumpability",
        citation="docs/OPERATOR_ALGEBRA.md: when dispersion Pi Phi (I - Lambda Pi) == 0, induced macro law Pi Phi Lambda is section-invariant.",
    ),
    InvarianceLawClause(
        operator="cgr",
        law_id="cgr_multiscale_telescoping_law",
        law_form="intertwining_lumpability",
        citation="docs/OPERATOR_ALGEBRA.md: composite defect D_{0->m} equals sum_s Pi_{s+1->m} D_{s->s+1} Pi_{0->s}.",
    ),
)

INVARIANCE_OBLIGATIONS: tuple[InvarianceObligation, ...] = (
    InvarianceObligation(
        operator="Cl",
        law_id="closure_inert_context_law",
        law_form="closure",
        certificate="closure_inert_context",
        invariant="Adding closure-inert facts or rules disjoint from the query's support path preserves query truth.",
        reference_module="qsd.epoch_i.closure",
    ),
    InvarianceObligation(
        operator="Cl",
        law_id="closure_idempotence_law",
        law_form="closure",
        certificate="closure_idempotence",
        invariant="Re-applying Cl to an already closed atom set returns the identical set: Cl(Cl(F, R), R) == Cl(F, R).",
        reference_module="qsd.epoch_i.closure",
    ),
    InvarianceObligation(
        operator="Cl",
        law_id="closure_premise_order_law",
        law_form="closure",
        certificate="closure_premise_order_invariance",
        invariant="Permuting fact or rule presentation order leaves the least fixed point Cl(F, R) unchanged.",
        reference_module="qsd.epoch_i.closure",
    ),
    InvarianceObligation(
        operator="neg",
        law_id="neg_involution_law",
        law_form="involution",
        certificate="double_negation_invariance",
        invariant="Double negation restores the exact original atom polarity: neg(neg(a)) == a.",
        reference_module="qsd.epoch_i.negate",
    ),
    InvarianceObligation(
        operator="inv",
        law_id="inverse_involution_law",
        law_form="involution",
        certificate="inverse_involution_invariance",
        invariant="Double inversion restores the exact original binary relation: inv(inv(R)) == R.",
        reference_module="qsd.epoch_i.invert_relation",
    ),
    InvarianceObligation(
        operator="inv",
        law_id="anti_automorphism_law",
        law_form="anti_automorphism",
        certificate="anti_automorphism_consistency",
        invariant="Inverting a composed relation equals composing the inverses in reverse order: inv(R o S) == inv(S) o inv(R).",
        reference_module="qsd.epoch_i.compose_relation",
    ),
    InvarianceObligation(
        operator="nf",
        law_id="quotient_idempotence_law",
        law_form="quotient",
        certificate="quotient_idempotence",
        invariant="Normal-form collapse over equivalence closure is idempotent across overlapping blocks: nf(nf(x)) == nf(x).",
        reference_module="qsd.epoch_i.normal_form",
    ),
    InvarianceObligation(
        operator="pi",
        law_id="projection_idempotence_law",
        law_form="projection",
        certificate="projection_idempotence",
        invariant="Repeated coordinate projection on the same key is idempotent: pi(pi(s, k), k) == pi(s, k).",
        reference_module="qsd.epoch_i.project",
    ),
    InvarianceObligation(
        operator="match",
        law_id="match_equivalence_law",
        law_form="equivalence",
        certificate="match_equivalence_invariance",
        invariant="Atom matching satisfies reflexivity, symmetry, and transitivity on grounded polarized atoms.",
        reference_module="qsd.epoch_i.match_atoms",
    ),
    InvarianceObligation(
        operator="addr",
        law_id="addr_selection_robustness_law",
        law_form="argmax_selection",
        certificate="selection_robustness",
        invariant="Sub-maximal distractor candidates do not alter the row-local argmax address.",
        reference_module="qsd.epoch_i.argmax_addr",
    ),
    InvarianceObligation(
        operator="rho",
        law_id="rho_injective_homomorphism_law",
        law_form="readout_expression",
        certificate="injective_readout_preservation",
        invariant="Injective readout preserves distinct geometry states faithfully without recomputing operator structure.",
        reference_module="qsd.epoch_i.readout_express",
    ),
    InvarianceObligation(
        operator="cpl",
        law_id="cpl_monoculture_gauge_invariance_law",
        law_form="bilinear_coupling",
        certificate="monoculture_gauge_invariance",
        invariant="Monoculture self-coupling K_u~u~ == K_uu is invariant under invertible channel gauge (G^T r, G^-1 a).",
        reference_module="qsd.pointer_action.gauge_twin_chimera",
    ),
    InvarianceObligation(
        operator="cpl",
        law_id="cpl_onsager_casimir_orthogonality_law",
        law_form="bilinear_coupling",
        certificate="onsager_casimir_orthogonality",
        invariant="Symmetric and skew parts satisfy K == S + N, Tr(S^T N) == 0, and rank-1 Cauchy-Schwarz det(S|span) <= 0.",
        reference_module="qsd.pointer_action.couple_pointers",
    ),
    InvarianceObligation(
        operator="comm",
        law_id="comm_similarity_conjugation_law",
        law_form="noncommutativity",
        certificate="similarity_conjugation_invariance",
        invariant="Commutator zero/non-zero and holonomy verdicts are covariant under invertible basis conjugation.",
        reference_module="qsd.pointer_action.commutator",
    ),
    InvarianceObligation(
        operator="transduce",
        law_id="transduce_frame_bystander_law",
        law_form="frame_conservation",
        certificate="frame_bystander_invariance",
        invariant="Frame-inert bystander atoms disjoint from Pre U Add are strictly preserved across transitions.",
        reference_module="qsd.pointer_action.transduce",
    ),
    InvarianceObligation(
        operator="flux",
        law_id="flux_potential_gauge_law",
        law_form="kirchhoff_hodge",
        certificate="potential_gauge_invariance",
        invariant="Gradient current, cycle current, and regime are invariant under zero-count edge padding and potential shifts.",
        reference_module="qsd.pointer_action.decompose_path_current",
    ),
    InvarianceObligation(
        operator="quad",
        law_id="quad_pair_swap_symmetry_law",
        law_form="quadratic_form",
        certificate="pair_swap_symmetry_invariance",
        invariant="Unordered pair swap (x_i, x_j) <-> (x_j, x_i) preserves midpoint M, Sym^2(D), and energy Q.",
        reference_module="qsd.pointer_action.homophily_energy",
    ),
    InvarianceObligation(
        operator="saddle",
        law_id="saddle_alphabeta_pruning_law",
        law_form="minimax_duality",
        certificate="alphabeta_pruning_invariance",
        invariant="Alpha-beta pruning returns the exact same rational game value as exhaustive minimax.",
        reference_module="qsd.pointer_action.alphabeta",
    ),
    InvarianceObligation(
        operator="saddle",
        law_id="saddle_desirability_superposition_law",
        law_form="minimax_duality",
        certificate="desirability_bellman_superposition",
        invariant="Linear task superposition z = sum_r w_r z^(r) satisfies the combined Todorov Bellman equation with zero residual.",
        reference_module="qsd.pointer_action.compose_desirability",
    ),
    InvarianceObligation(
        operator="cgr",
        law_id="cgr_lumpable_section_law",
        law_form="intertwining_lumpability",
        certificate="lumpable_section_invariance",
        invariant="When intra-fibre dispersion Pi Phi (I - Lambda Pi) == 0, induced macro law Pi Phi Lambda is independent of section Lambda.",
        reference_module="qsd.pointer_action.defect_decomposition",
    ),
    InvarianceObligation(
        operator="cgr",
        law_id="cgr_multiscale_telescoping_law",
        law_form="intertwining_lumpability",
        certificate="multiscale_defect_telescoping",
        invariant="Direct composite coarse-graining defect D_{0->m} equals sum_s Pi_{s+1->m} D_{s->s+1} Pi_{0->s} across scales.",
        reference_module="qsd.pointer_action.multiscale_defect_telescope",
    ),
)


def derive_invariance_obligations(operators: Iterable[str]) -> tuple[InvarianceObligation, ...]:
    """Derive all law-induced same-answer invariance obligations for `operators`."""

    present = set(operators or ())
    unknown = present - set(OPERATOR_AXES)
    if unknown:
        raise UnderivableScopeError(f"Unknown operator(s) outside QSD algebra: {sorted(unknown)}")
    return tuple(
        sorted(
            (ob for ob in INVARIANCE_OBLIGATIONS if ob.operator in present),
            key=lambda ob: (ob.operator, ob.certificate),
        )
    )


def derive_relation_obligations(operators: Iterable[str]) -> tuple[RelationObligation, ...]:
    """Derive all law-induced endpoint-relation obligations for `operators`."""

    present = set(operators or ())
    unknown = present - set(OPERATOR_AXES)
    if unknown:
        raise UnderivableScopeError(f"Unknown operator(s) outside QSD algebra: {sorted(unknown)}")
    return tuple(
        sorted(
            (ob for ob in RELATION_OBLIGATIONS if ob.operator in present),
            key=lambda ob: (ob.operator, ob.law_id, ob.relation_type),
        )
    )


@dataclass(frozen=True)
class Cell:
    """One derived cell in a scope's discernment grid."""

    generation: int
    values: tuple[tuple[str, str], ...]

    @property
    def cell_id(self) -> str:
        parts = [f"g{self.generation}"] + [f"{axis}_{val}" for axis, val in self.values]
        return ".".join(parts)


def derive_grid(
    operators: Iterable[str],
    depth_min: int = 0,
    depth_max: int | None = 0,
) -> tuple[Cell, ...]:
    """Mechanically derive the positive contrast-cell grid for `(operators, [depth_min, depth_max])`."""

    ops = sorted(set(operators))
    if depth_max is None:
        raise UnderivableScopeError("Unbounded generation band: depth_max must be a finite integer")
    if depth_min < 0 or depth_max < depth_min:
        raise UnderivableScopeError(f"Malformed generation band [{depth_min}, {depth_max}]")
    if depth_max >= 1 and "Cl" not in ops:
        raise UnderivableScopeError("Generation depth >= 1 requires closure operator 'Cl' in scope")

    axes: dict[str, ContrastAxis] = {}
    for op in ops:
        if op not in OPERATOR_AXES:
            raise UnderivableScopeError(f"{op!r} is not a canonical QSD operator")
        contribution = OPERATOR_AXES[op]
        if contribution is None:
            raise UnderivableScopeError(f"Contrast axes for {op!r} are not yet derived")
        for axis in contribution:
            axes[axis.name] = axis
    for required_ops, contribution in CONTEXTUAL_AXES:
        if required_ops <= set(ops):
            for axis in contribution:
                axes[axis.name] = axis

    names = sorted(axes)
    cells: list[Cell] = []
    for generation in range(depth_min, depth_max + 1):
        for combo in _product(*[axes[n].values for n in names]):
            cells.append(Cell(generation, tuple(zip(names, combo))))
    return tuple(cells)


def grid_ids(grid: Iterable[Cell]) -> tuple[str, ...]:
    """Return canonical dot-separated cell identifiers for `grid`."""

    return tuple(c.cell_id for c in grid)


def grid_sha256(grid: Iterable[Cell]) -> str:
    """Deterministic SHA-256 pin of sorted derived cell identifiers."""

    payload = json.dumps(sorted(grid_ids(grid))).encode("utf-8")
    return "sha256:" + hashlib.sha256(payload).hexdigest()


# ---------------------------------------------------------------------------
# Constructive Impostor-Separation Engine (Relative Completeness Verifier)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ImpostorSeparationEntry:
    """Certificate that a single registered obligation is non-redundant and separating."""

    operator: str
    obligation_kind: str
    obligation_id: str
    impostor_name: str
    passes_when_omitted: bool
    refuted_when_retained: bool


@dataclass(frozen=True)
class ImpostorSeparationReport:
    """Complete constructive necessity and separation report across all 21 operators."""

    operators_verified: tuple[str, ...]
    axis_count: int
    invariance_count: int
    relation_count: int
    total_obligations_verified: int
    entries: tuple[ImpostorSeparationEntry, ...]
    all_true_kernels_pass: bool
    all_impostors_separated: bool
    compositional_xor_requires_product_grid: bool

    def __getitem__(self, key: str) -> Any:
        if hasattr(self, key) and not key.startswith("_"):
            return getattr(self, key)
        raise KeyError(key)


def _build_operator_harnesses() -> dict[
    str,
    tuple[
        Any,
        dict[str, Callable[[Any], bool]],
        dict[str, tuple[str, Any]],
    ],
]:
    """Build executable reference harnesses, obligation checks, and impostors for all 21 operators."""

    from . import epoch_i as ei
    from . import pointer_action as pa

    harnesses: dict[str, tuple[Any, dict[str, Callable[[Any], bool]], dict[str, tuple[str, Any]]]] = {}

    # 1. Cl
    a_p = ei.Atom("edge", ("n0", "n1"))
    a_q = ei.Atom("edge", ("n1", "n2"))
    a_r = ei.Atom("edge", ("n2", "n3"))
    a_inert = ei.Atom("tag", ("isolated",))
    r_step1 = ei.Rule((ei.Atom("edge", ("?x", "?y")), ei.Atom("edge", ("?y", "?z"))), ei.Atom("path2", ("?x", "?z")))
    r_step2 = ei.Rule((ei.Atom("path2", ("?x", "?y")), ei.Atom("edge", ("?y", "?z"))), ei.Atom("path3", ("?x", "?z")))

    def _cl_one_step(facts: Iterable[ei.Atom], rules: Iterable[ei.Rule] = ()) -> frozenset[ei.Atom]:
        known = set(facts)
        snap = tuple(sorted(known))
        out = set(known)
        for rule in rules:
            substs: list[dict[str, str]] = [{}]
            for prem in rule.premises:
                nxt: list[dict[str, str]] = []
                for s in substs:
                    for cand in snap:
                        m = ei._unify_atom(prem, cand, s)
                        if m is not None:
                            nxt.append(m)
                substs = nxt
            for s in substs:
                out.add(ei._instantiate_atom(rule.conclusion, s))
        return frozenset(out)

    def _cl_order_fragile(facts: Iterable[ei.Atom], rules: Iterable[ei.Rule] = ()) -> frozenset[ei.Atom]:
        flist = list(facts)
        if flist != sorted(flist):
            return frozenset(flist)
        return ei.closure(flist, rules)

    harnesses["Cl"] = (
        ei.closure,
        {
            "axis:closure_support": lambda fn: (
                ei.Atom("path2", ("n0", "n2")) in fn([a_p, a_q], [r_step1])
                and ei.Atom("path2", ("n0", "n2")) not in fn([a_p], [r_step1])
            ),
            "invariance:closure_inert_context_law": lambda fn: (
                (ei.Atom("path2", ("n0", "n2")) in fn([a_p, a_q], [r_step1]))
                == (ei.Atom("path2", ("n0", "n2")) in fn([a_p, a_q, a_inert], [r_step1]))
            ),
            "invariance:closure_idempotence_law": lambda fn: (
                fn(fn([a_p, a_q, a_r], [r_step1, r_step2]), [r_step1, r_step2])
                == fn([a_p, a_q, a_r], [r_step1, r_step2])
            ),
            "invariance:closure_premise_order_law": lambda fn: (
                fn([a_p, a_q], [r_step1]) == fn([a_q, a_p], [r_step1])
            ),
        },
        {
            "axis:closure_support": (
                "saturate_unconditional_conclusions",
                lambda facts, rules=(): frozenset(facts) | {ei.Atom("path2", ("n0", "n2")), ei.Atom("path3", ("n0", "n3"))},
            ),
            "invariance:closure_inert_context_law": (
                "distractor_poisoned_closure",
                lambda facts, rules=(): frozenset(facts) if a_inert in set(facts) else ei.closure(facts, rules),
            ),
            "invariance:closure_idempotence_law": (
                "single_round_non_idempotent_step",
                _cl_one_step,
            ),
            "invariance:closure_premise_order_law": (
                "lexicographic_presentation_only_closure",
                _cl_order_fragile,
            ),
        },
    )

    # 2. neg
    neg_pos_probe = ei.Atom("active", ("u0",), False)
    neg_neg_probe = ei.Atom("active", ("u1",), True)
    neg_latch_target = ei.Atom("active", ("u0",), True)

    harnesses["neg"] = (
        ei.negate,
        {
            "axis:polarity": lambda fn: (
                fn(neg_pos_probe) == ei.Atom("active", ("u0",), True)
                and fn(neg_neg_probe) == ei.Atom("active", ("u1",), False)
            ),
            "invariance:neg_involution_law": lambda fn: (
                fn(fn(neg_pos_probe)) == neg_pos_probe and fn(fn(neg_neg_probe)) == neg_neg_probe
            ),
        },
        {
            "axis:polarity": ("identity_polarity_noop", lambda a: a),
            "invariance:neg_involution_law": (
                "irreversible_negative_latch",
                lambda a: a if a == neg_latch_target else ei.negate(a),
            ),
        },
    )

    # 3. inv (bundle of (invert_fn, compose_fn))
    swap_tau = {"a": "a_alt", "a_alt": "a", "b": "b_alt", "b_alt": "b", "c": "c"}
    rel_r = {("a", "b")}
    rel_s = {("b", "c")}

    harnesses["inv"] = (
        (ei.invert_relation, ei.compose_relation),
        {
            "axis:inv_mode": lambda pair: (
                pair[0](rel_r) == frozenset({("b", "a")})
                and pair[1](rel_r, rel_s) == frozenset({("a", "c")})
                and pair[0](pair[1](rel_r, rel_s)) == frozenset({("c", "a")})
            ),
            "invariance:inverse_involution_law": lambda pair: (
                pair[0](pair[0](rel_r)) == frozenset(rel_r)
            ),
            "invariance:anti_automorphism_law": lambda pair: (
                pair[0](pair[1](rel_r, rel_s)) == pair[1](pair[0](rel_s), pair[0](rel_r))
            ),
        },
        {
            "axis:inv_mode": (
                "conjugated_vertex_dagger_automorphism",
                (
                    lambda rel: frozenset((swap_tau.get(y, y), swap_tau.get(x, x)) for x, y in rel),
                    ei.compose_relation,
                ),
            ),
            "invariance:inverse_involution_law": (
                "one_way_sorted_orienter",
                (
                    lambda rel: frozenset((max(x, y), min(x, y)) for x, y in rel),
                    ei.compose_relation,
                ),
            ),
            "invariance:anti_automorphism_law": (
                "covariant_order_composer",
                (
                    ei.invert_relation,
                    lambda left, right: (
                        ei.compose_relation(right, left)
                        if any(x > y for x, y in left)
                        else ei.compose_relation(left, right)
                    ),
                ),
            ),
        },
    )

    # 4. nf
    harnesses["nf"] = (
        ei.normal_form,
        {
            "axis:equivalence_status": lambda fn: (
                fn([("e0", "e1")], "e1") == "e0" and fn([("e0", "e1")], "e2") == "e2"
            ),
            "invariance:quotient_idempotence_law": lambda fn: (
                fn([("e0", "e1"), ("e1", "e2")], fn([("e0", "e1"), ("e1", "e2")], "e2"))
                == fn([("e0", "e1"), ("e1", "e2")], "e2")
            ),
        },
        {
            "axis:equivalence_status": ("unmerged_identity_quotient", lambda classes, x: x),
            "invariance:quotient_idempotence_law": (
                "nontransitive_first_block_lookup",
                lambda classes, x: next((tuple(b)[0] for b in classes if x in tuple(b)), x),
            ),
        },
    )

    # 5. pi
    st_pi = {"coord_0": "v0", "coord_1": "v1"}
    harnesses["pi"] = (
        ei.project,
        {
            "axis:projection_coord": lambda fn: (
                fn(st_pi, "coord_0") == {"coord_0": "v0"} and fn(st_pi, "coord_1") == {"coord_1": "v1"}
            ),
            "invariance:projection_idempotence_law": lambda fn: (
                fn(fn(st_pi, "coord_1"), "coord_1") == fn(st_pi, "coord_1")
            ),
        },
        {
            "axis:projection_coord": (
                "fixed_coord_0_projector",
                lambda s, k, base=None: ei.project(s if "coord_0" in s else st_pi, "coord_0", base),
            ),
            "invariance:projection_idempotence_law": (
                "reprojection_mutating_projector",
                lambda s, k, base=None: {k: str(s[k]) + "_reproj"} if len(s) == 1 else ei.project(s, k, base),
            ),
        },
    )

    # 6. match
    m_a0 = ei.Atom("rel", ("x",), False)
    m_a1 = ei.Atom("rel", ("x",), True)
    m_alias = ei.Atom("rel_alias", ("x",), False)

    harnesses["match"] = (
        ei.match_atoms,
        {
            "axis:match_support": lambda fn: (
                fn(m_a0, ei.Atom("rel", ("x",), False)) is True and fn(m_a0, m_a1) is False
            ),
            "invariance:match_equivalence_law": lambda fn: (
                fn(m_a0, m_a0) is True
                and fn(m_a0, m_alias) == fn(m_alias, m_a0)
                and not (fn(m_a0, m_alias) and fn(m_alias, m_a1) and not fn(m_a0, m_a1))
            ),
        },
        {
            "axis:match_support": ("indiscrete_true_matcher", lambda left, right: True),
            "invariance:match_equivalence_law": (
                "asymmetric_alias_matcher",
                lambda left, right: True if (left == m_a0 and right == m_alias) else ei.match_atoms(left, right),
            ),
        },
    )

    # 7. compare: unified evaluator (carrier_kind, lhs, rhs, direction, threshold_mode, fixed_thresh)
    def _compare_true(
        carrier_kind: str,
        lhs: object,
        rhs: object,
        direction: str = "gt",
        threshold_mode: str = "reference_item",
        fixed_thresh: object = 0,
    ) -> object:
        if carrier_kind == "ordering":
            edges = [("hi", "mid"), ("mid", "lo")]
            res = ei.compare_order_closure(edges, str(lhs), str(rhs))
            return res == direction
        target = rhs if threshold_mode == "reference_item" else fixed_thresh
        return ei.compare_values(lhs, target, direction)

    harnesses["compare"] = (
        _compare_true,
        {
            "axis:carrier_kind": lambda fn: (
                fn("ordering", "hi", "lo", "gt", "reference_item", 0) is True
                and fn("ordering", "lo", "hi", "gt", "reference_item", 0) is False
                and fn("quantity", 5, 3, "gt", "reference_item", 0) is True
            ),
            "axis:comparison_direction": lambda fn: (
                fn("quantity", 3, 3, "gt", "reference_item", 0) is False
                and fn("quantity", 3, 3, "ge", "reference_item", 0) is True
                and fn("quantity", 2, 3, "lt", "reference_item", 0) is True
                and fn("quantity", 3, 3, "le", "reference_item", 0) is True
            ),
            "axis:comparison_threshold": lambda fn: (
                fn("quantity", 4, 2, "gt", "reference_item", 10) is True
                and fn("quantity", 4, 2, "gt", "fixed_threshold", 10) is False
            ),
        },
        {
            "axis:carrier_kind": (
                "ordering_blind_quantity_comparator",
                lambda ck, l, r, d="gt", tm="reference_item", ft=0: (
                    True if ck == "ordering" else _compare_true(ck, l, r, d, tm, ft)
                ),
            ),
            "axis:comparison_direction": (
                "strict_only_ge_impostor",
                lambda ck, l, r, d="gt", tm="reference_item", ft=0: _compare_true(
                    ck, l, r, ("gt" if d == "ge" else d), tm, ft
                ),
            ),
            "axis:comparison_threshold": (
                "reference_item_ignoring_fixed_threshold",
                lambda ck, l, r, d="gt", tm="reference_item", ft=0: _compare_true(
                    ck, l, r, d, "reference_item", ft
                ),
            ),
        },
    )

    # 8. disj
    def _disj_true(branches: Iterable[dict[str, object]]) -> bool:
        return ei.branch_disj(branches, lambda b: b.get("role") == "licensed")

    harnesses["disj"] = (
        _disj_true,
        {
            "axis:branch_cardinality": lambda fn: (
                fn([]) is False
                and fn([{"eliminated": False, "role": "licensed"}]) is True
                and fn(
                    [
                        {"eliminated": False, "role": "excluded"},
                        {"eliminated": False, "role": "licensed"},
                    ]
                )
                is True
            ),
            "axis:disjunct_role": lambda fn: (
                fn([{"eliminated": False, "role": "licensed"}]) is True
                and fn([{"eliminated": False, "role": "excluded"}]) is False
                and fn([{"eliminated": False, "role": "unresolved"}]) is False
            ),
        },
        {
            "axis:branch_cardinality": (
                "singleton_only_branch_evaluator",
                lambda branches: (
                    False
                    if sum(1 for b in branches if not b.get("eliminated", False)) > 1
                    else _disj_true(branches)
                ),
            ),
            "axis:disjunct_role": (
                "unresolved_conflating_disjunct_evaluator",
                lambda branches: ei.branch_disj(
                    branches, lambda b: b.get("role") in ("licensed", "unresolved")
                ),
            ),
        },
    )

    # 9. sat: structured finite constraint model evaluator
    def _sat_true(
        kind: str,
        space: str,
        modality: str,
        target_card: str,
    ) -> bool | int:
        dom = (0, 1, 2)
        if space == "set_selection":
            subsets = list(combinations(dom, 2))
            feasible = [s for s in subsets if (0 in s and 1 in s) if kind == "membership"] or [
                s for s in subsets if sum(s) >= 2
            ]
            if modality == "count":
                return len(feasible)
            return len(feasible) > 0

        def _c(m: dict[str, int]) -> bool:
            if target_card == "zero":
                return False
            if target_card == "one":
                return m["u"] == 0 and m["v"] == 2
            if kind == "membership":
                return m["u"] in (0, 1)
            if kind == "exclusion":
                return m["u"] != 2
            if kind == "ordering":
                return m["u"] < m["v"]
            if kind == "adjacency":
                return abs(m["u"] - m["v"]) == 1
            if kind == "cardinality":
                return (m["u"] + m["v"]) == 2
            return True

        q_pred = (lambda m: m["u"] == 0) if modality in ("may", "must") else None
        return ei.finite_sat(("u", "v"), dom, _c, modality=modality, query=q_pred)

    harnesses["sat"] = (
        _sat_true,
        {
            "axis:constraint_kind": lambda fn: (
                fn("ordering", "ordered_assignment", "count", "many") == 3
                and fn("adjacency", "ordered_assignment", "count", "many") == 4
                and fn("cardinality", "ordered_assignment", "count", "many") == 3
            ),
            "axis:query_modality": lambda fn: (
                fn("ordering", "ordered_assignment", "feasible", "many") is True
                and fn("ordering", "ordered_assignment", "may", "many") is True
                and fn("ordering", "ordered_assignment", "must", "many") is False
                and fn("ordering", "ordered_assignment", "count", "many") == 3
            ),
            "axis:feasible_assignment_cardinality": lambda fn: (
                fn("membership", "ordered_assignment", "count", "zero") == 0
                and fn("membership", "ordered_assignment", "count", "one") == 1
                and fn("membership", "ordered_assignment", "count", "many") == 6
            ),
            "axis:feasible_assignment_space": lambda fn: (
                fn("cardinality", "ordered_assignment", "count", "many") == 3
                and fn("cardinality", "set_selection", "count", "many") == 2
            ),
        },
        {
            "axis:constraint_kind": (
                "adjacency_blind_sat_impostor",
                lambda kind, space, modality, card: (
                    9 if kind == "adjacency" else _sat_true(kind, space, modality, card)
                ),
            ),
            "axis:query_modality": (
                "must_as_may_modal_impostor",
                lambda kind, space, modality, card: _sat_true(
                    kind, space, ("may" if modality == "must" else modality), card
                ),
            ),
            "axis:feasible_assignment_cardinality": (
                "first_witness_truncating_counter",
                lambda kind, space, modality, card: (
                    min(1, int(_sat_true(kind, space, modality, card)))
                    if card == "many" and kind == "membership"
                    else _sat_true(kind, space, modality, card)
                ),
            ),
            "axis:feasible_assignment_space": (
                "ordered_tuple_for_subset_space_impostor",
                lambda kind, space, modality, card: _sat_true(kind, "ordered_assignment", modality, card),
            ),
        },
    )

    # 10. addr
    harnesses["addr"] = (
        ei.argmax_addr,
        {
            "axis:candidate_index": lambda fn: (
                fn({"idx_0": Fraction(3, 2), "idx_1": Fraction(1, 2)}) == "idx_0"
                and fn({"idx_0": Fraction(1, 2), "idx_1": Fraction(3, 2)}) == "idx_1"
            ),
            "invariance:addr_selection_robustness_law": lambda fn: (
                fn({"idx_0": Fraction(1, 2), "idx_1": Fraction(3, 2)})
                == fn({"idx_0": Fraction(1, 2), "idx_1": Fraction(3, 2), "idx_2": Fraction(-5, 1)})
            ),
        },
        {
            "axis:candidate_index": ("constant_first_slot_selector", lambda scores: "idx_0"),
            "invariance:addr_selection_robustness_law": (
                "distractor_hijacked_selector",
                lambda scores: "idx_2" if "idx_2" in scores else ei.argmax_addr(scores),
            ),
        },
    )

    # 11. pol
    closed_pol = frozenset({ei.Atom("known", ("a",), False)})
    unproven_pol = ei.Atom("known", ("b",), False)
    harnesses["pol"] = (
        ei.apply_policy,
        {
            "axis:policy_partition": lambda fn: (
                fn(closed_pol, unproven_pol, mode="closed_binary") == "False"
                and fn(closed_pol, unproven_pol, mode="open_ternary") == "Unknown"
            ),
        },
        {
            "axis:policy_partition": (
                "closed_world_only_policy",
                lambda closed_atoms, query, mode="closed_binary": ei.apply_policy(
                    closed_atoms, query, mode="closed_binary"
                ),
            ),
        },
    )

    # 12. sup
    harnesses["sup"] = (
        ei.support_transition,
        {
            "relation:sup_non_monotonicity_support_transition_law": lambda fn: (
                fn(("A", "B", "C"), ("A", "B", "C"), [], [("B", "C")], "C") == ("supported", "undermined", "MOVE")
                and fn(("A", "B", "C"), ("A", "B", "C"), [("B", "C")], [("A", "B"), ("B", "C")], "C")
                == ("undermined", "supported", "MOVE")
                and fn(("A", "B", "C"), ("A", "B", "C"), [], [], "C") == ("supported", "supported", "HOLD")
            ),
        },
        {
            "relation:sup_non_monotonicity_support_transition_law": (
                "monotone_attack_ignoring_support",
                lambda nodes, base, before, after, claim: ("supported", "supported", "HOLD"),
            ),
        },
    )

    # 13. exists
    harnesses["exists"] = (
        ei.scoped_exists,
        {
            "axis:quantifier_scope": lambda fn: (
                fn(("u0", "u1", "u2"), ("u2",)) is True and fn(("u0", "u1"), ("u2",)) is False
            ),
            "axis:witness_cardinality": lambda fn: (
                fn(("u0", "u1", "u2"), ()) is False
                and fn(("u0", "u1", "u2"), ("u1",)) is True
                and fn(("u0", "u1", "u2"), ("u0", "u1")) is True
            ),
        },
        {
            "axis:quantifier_scope": (
                "unscoped_nonempty_witness_impostor",
                lambda scope, witnesses: bool(set(witnesses)),
            ),
            "axis:witness_cardinality": (
                "unique_witness_parity_impostor",
                lambda scope, witnesses: len(set(scope) & set(witnesses)) == 1,
            ),
        },
    )

    # 14. rho
    codebook_rho = {"g_0": "surf_0", "g_1": "surf_1"}
    harnesses["rho"] = (
        ei.readout_express,
        {
            "invariance:rho_injective_homomorphism_law": lambda fn: (
                fn("g_0", codebook_rho) != fn("g_1", codebook_rho)
                and fn("g_0", codebook_rho) == "surf_0"
                and fn("g_1", codebook_rho) == "surf_1"
            ),
        },
        {
            "invariance:rho_injective_homomorphism_law": (
                "collapsing_constant_readout",
                lambda g, cb: "surf_0",
            ),
        },
    )

    # 15. cpl: bundle (couple_pointers, chiral_ring_instability, gauge_twin_chimera, rank_one_saddle)
    r2 = ((1, 0), (0, 1))
    a2 = ((0, 1), (-1, 0))
    g_inv_invol = ((1, 0), (0, -1))  # G == G^-1 != I: chimera_skew == 0!
    g_shear = ((1, 2), (0, 1))       # G != G^-1: chimera_skew != 0!

    harnesses["cpl"] = (
        (pa.couple_pointers, pa.chiral_ring_instability, pa.gauge_twin_chimera, pa.rank_one_saddle),
        {
            "axis:channel_rank_feasibility": lambda b: (
                b[0](r2, a2, channel_bound=2).rank_feasible is True
                and b[0](r2, a2, channel_bound=1).rank_feasible is False
            ),
            "axis:chiral_ring_regime": lambda b: (
                b[1](decay_a=1, coupling_k=Fraction(3, 2)).hopf_unstable is False
                and b[1](decay_a=1, coupling_k=3).hopf_unstable is True
                and b[1](decay_a=1, coupling_k=3, symmetric_coupling=True).oscillatory is False
            ),
            "axis:chimera_gauge_regime": lambda b: (
                b[2]((1, 1), (1, 1), g_inv_invol).chimera_skew == 0
                and b[2]((1, 0), (0, 1), g_shear).chimera_skew != 0
            ),
            "axis:chimera_symmetric_shift_regime": lambda b: (
                b[2]((1, 1), (1, 1), ((1, 0), (0, 1))).chimera_moves is False
                and b[2]((1, 1), (1, 1), ((-1, 0), (0, -1))).chimera_skew == 0
                and b[2]((1, 1), (1, 1), ((-1, 0), (0, -1))).chimera_symmetric == Fraction(-2)
                and b[2]((1, 1), (1, 1), ((-1, 0), (0, -1))).chimera_moves is True
            ),
            "invariance:cpl_monoculture_gauge_invariance_law": lambda b: (
                b[2]((2, -1), (3, 5), g_shear).monoculture_hold is True
                and b[2]((1, 1), (1, 1), ((-1, 0), (0, -1))).monoculture_hold is True
            ),
            "invariance:cpl_onsager_casimir_orthogonality_law": lambda b: (
                sum(
                    b[0](((1, 2), (3, 1)), ((2, -1), (1, 4)), 2).symmetric[i][j]
                    * b[0](((1, 2), (3, 1)), ((2, -1), (1, 4)), 2).skew[i][j]
                    for i in range(2)
                    for j in range(2)
                )
                == 0
                and b[3]((1, 0), (0, 1)).det_symmetric_on_span < 0
            ),
        },
        {
            "axis:channel_rank_feasibility": (
                "unbounded_channel_rank_gate",
                (
                    lambda r, a, channel_bound: pa.CouplingVerdict(
                        *(
                            lambda v: (
                                v.coupling,
                                v.symmetric,
                                v.skew,
                                channel_bound,
                                v.rank,
                                v.relative_rank,
                                True,
                            )
                        )(pa.couple_pointers(r, a, channel_bound))
                    ),
                    pa.chiral_ring_instability,
                    pa.gauge_twin_chimera,
                    pa.rank_one_saddle,
                ),
            ),
            "axis:chiral_ring_regime": (
                "wrong_k_gt_a_hopf_threshold",
                (
                    pa.couple_pointers,
                    lambda decay_a, coupling_k, cubic_b=None, symmetric_coupling=False: (
                        lambda v: pa.ChiralRingVerdict(
                            jacobian=v.jacobian,
                            symmetric=v.symmetric,
                            skew=v.skew,
                            relative_jacobian=v.relative_jacobian,
                            sync_eigenvalue=v.sync_eigenvalue,
                            re_rotational=v.re_rotational,
                            im_rotational_sq=v.im_rotational_sq,
                            char_poly_rel=v.char_poly_rel,
                            hopf_unstable=(pa.q(coupling_k) > pa.q(decay_a) and not symmetric_coupling),
                            oscillatory=v.oscillatory,
                            limit_cycle_radius_sq=v.limit_cycle_radius_sq,
                            limit_cycle_omega_sq=v.limit_cycle_omega_sq,
                        )
                    )(
                        pa.chiral_ring_instability(
                            decay_a, coupling_k, cubic_b=cubic_b, symmetric_coupling=symmetric_coupling
                        )
                    ),
                    pa.gauge_twin_chimera,
                    pa.rank_one_saddle,
                ),
            ),
            "axis:chimera_gauge_regime": (
                "chimera_skew_zeroing_twin_evaluator",
                (
                    pa.couple_pointers,
                    pa.chiral_ring_instability,
                    lambda r, a, g: (
                        lambda v: pa.GaugeTwinVerdict(
                            coupling=v.coupling,
                            symmetric=v.symmetric,
                            skew=v.skew,
                            monoculture_hold=v.monoculture_hold,
                            chimera_skew=Fraction(0),
                            chimera_symmetric=v.chimera_symmetric,
                            chimera_moves=v.chimera_moves,
                        )
                    )(pa.gauge_twin_chimera(r, a, g)),
                    pa.rank_one_saddle,
                ),
            ),
            "axis:chimera_symmetric_shift_regime": (
                "skew_only_blind_to_symmetric_sign_reversal",
                (
                    pa.couple_pointers,
                    pa.chiral_ring_instability,
                    lambda r, a, g: (
                        lambda v: pa.GaugeTwinVerdict(
                            coupling=v.coupling,
                            symmetric=v.symmetric,
                            skew=v.skew,
                            monoculture_hold=v.monoculture_hold,
                            chimera_skew=v.chimera_skew,
                            chimera_symmetric=v.coupling[0][0],
                            chimera_moves=(v.chimera_skew != 0),
                        )
                    )(pa.gauge_twin_chimera(r, a, g)),
                    pa.rank_one_saddle,
                ),
            ),
            "invariance:cpl_monoculture_gauge_invariance_law": (
                "non_contragredient_twin_writer",
                (
                    pa.couple_pointers,
                    pa.chiral_ring_instability,
                    lambda r, a, g: (
                        lambda v: pa.GaugeTwinVerdict(
                            coupling=v.coupling,
                            symmetric=v.symmetric,
                            skew=v.skew,
                            monoculture_hold=False,
                            chimera_skew=v.chimera_skew,
                            chimera_symmetric=v.chimera_symmetric,
                            chimera_moves=v.chimera_moves,
                        )
                    )(pa.gauge_twin_chimera(r, a, g)),
                    pa.rank_one_saddle,
                ),
            ),
            "invariance:cpl_onsager_casimir_orthogonality_law": (
                "skew_contaminated_symmetric_split",
                (
                    pa.couple_pointers,
                    pa.chiral_ring_instability,
                    pa.gauge_twin_chimera,
                    lambda r, a: pa.RankOneSaddle(
                        gram=Fraction(1),
                        det_symmetric_on_span=Fraction(1, 4),
                        closed_form=Fraction(1, 4),
                        is_saddle=False,
                    ),
                ),
            ),
        },
    )

    # 16. comm
    m_rot = ((0, -1), (1, 0))
    m_shr = ((1, 1), (0, 1))
    p_basis = ((1, 2), (0, 1))
    p_basis_inv = pa.inverse(p_basis)

    harnesses["comm"] = (
        pa.commutator,
        {
            "axis:composition_commutativity": lambda fn: (
                pa.is_zero(fn(((2, 0), (0, 2)), m_shr)) is True
                and pa.is_zero(fn(m_rot, m_shr)) is False
            ),
            "invariance:comm_similarity_conjugation_law": lambda fn: (
                pa.matmul(pa.matmul(p_basis, fn(m_rot, m_shr)), p_basis_inv)
                == fn(
                    pa.matmul(pa.matmul(p_basis, m_rot), p_basis_inv),
                    pa.matmul(pa.matmul(p_basis, m_shr), p_basis_inv),
                )
            ),
        },
        {
            "axis:composition_commutativity": (
                "abelian_zero_commutator",
                lambda a, b: ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
            ),
            "invariance:comm_similarity_conjugation_law": (
                "basis_dependent_entry_bias_bracket",
                lambda a, b: pa.madd(
                    pa.commutator(a, b),
                    ((pa.q(a[0][1]) + Fraction(1) if pa.q(a[0][0]) != 0 and pa.q(a[1][0]) != 0 else Fraction(0), Fraction(0)), (Fraction(0), Fraction(0))),
                ),
            ),
        },
    )

    # 17. transduce
    act_cat = pa.action("cat", pre={"seed"}, delete={"seed"}, add={"done"}, cost=(3,), gain=(5,))
    act_solv = pa.action("solv", pre={"seed"}, delete={"seed"}, add={"done"}, cost=(1,), gain=(2,))

    def _transduce_true_probe(state: set[str], res: tuple[int, ...], act: pa.TransductionAction) -> tuple[bool, frozenset[str]]:
        try:
            s_out, _ = pa.transduce(state, res, act)
            return True, s_out
        except pa.TransductionError:
            return False, frozenset(state)

    harnesses["transduce"] = (
        _transduce_true_probe,
        {
            "axis:cone_payment_feasibility": lambda fn: (
                fn({"seed", "bystander"}, (2,), act_solv)[0] is True
                and fn({"seed", "bystander"}, (1,), act_cat)[0] is False
            ),
            "invariance:transduce_frame_bystander_law": lambda fn: (
                "bystander" in fn({"seed", "bystander"}, (2,), act_solv)[1]
            ),
        },
        {
            "axis:cone_payment_feasibility": (
                "post_gain_net_solvency_impostor",
                lambda state, res, act: (
                    act.pre <= set(state)
                    and all(pa.q(r) - c + g >= 0 for r, c, g in zip(res, act.cost, act.gain)),
                    (frozenset(state) - act.delete) | act.add,
                ),
            ),
            "invariance:transduce_frame_bystander_law": (
                "bystander_erasing_transducer",
                lambda state, res, act: (
                    _transduce_true_probe(state, res, act)[0],
                    act.add,
                ),
            ),
        },
    )

    # 18. flux
    harnesses["flux"] = (
        pa.decompose_path_current,
        {
            "axis:path_current_regime": lambda fn: (
                fn(("u", "v", "w"), {}, progress=0).regime == "rest"
                and fn(("u", "v", "w"), {("u", "v"): 2}, progress=1).regime == "productive"
                and fn(("u", "v", "w"), {("u", "v"): 2}, progress=-1).regime == "regressive"
                and fn(("u", "v", "w"), {("u", "v"): 2, ("v", "u"): 2}, progress=0).regime == "reciprocal_churn"
                and fn(("u", "v", "w"), {("u", "v"): 1, ("v", "w"): 1, ("u", "w"): 1, ("w", "u"): 1}, progress=0).regime
                == "unproductive_transport"
                and fn(("u", "v", "w"), {("u", "v"): 2, ("v", "w"): 2, ("w", "u"): 2}, progress=0).regime
                == "cyclic_livelock"
            ),
            "invariance:flux_potential_gauge_law": lambda fn: (
                fn(("u", "v", "w"), {("u", "v"): 1, ("v", "w"): 1}, progress=0).regime
                == fn(("u", "v", "w"), {("u", "v"): 1, ("v", "w"): 1, ("w", "u"): 0}, progress=0).regime
            ),
        },
        {
            "axis:path_current_regime": (
                "traffic_blind_net_current_classifier",
                lambda verts, flows, progress=0: (
                    lambda v: pa.PathCurrentVerdict(
                        vertices=v.vertices,
                        edges=v.edges,
                        traffic=v.traffic,
                        current=v.current,
                        divergence=v.divergence,
                        gradient_part=v.gradient_part,
                        cycle_part=v.cycle_part,
                        regime=("rest" if v.regime == "reciprocal_churn" else v.regime),
                    )
                )(pa.decompose_path_current(verts, flows, progress=progress)),
            ),
            "invariance:flux_potential_gauge_law": (
                "zero_count_edge_support_hallucinator",
                lambda verts, flows, progress=0: (
                    lambda v: pa.PathCurrentVerdict(
                        vertices=v.vertices,
                        edges=v.edges,
                        traffic=v.traffic,
                        current=v.current,
                        divergence=v.divergence,
                        gradient_part=v.gradient_part,
                        cycle_part=v.cycle_part,
                        regime=("cyclic_livelock" if ("w", "u") in flows and flows[("w", "u")] == 0 else v.regime),
                    )
                )(pa.decompose_path_current(verts, flows, progress=progress)),
            ),
        },
    )

    # 19. quad
    h_const = ((-1, 0), (0, 1))
    h_pos_dep = lambda m: ((-1 - m[0], Fraction(0)), (Fraction(0), 1 + m[1]))  # noqa: E731

    harnesses["quad"] = (
        pa.homophily_energy,
        {
            "axis:hessian_pair_polarity": lambda fn: (
                fn((2, 1), (0, 1), h_const).energy < 0
                and fn((2, 2), (0, 0), h_const).energy == 0
                and fn((1, 2), (1, 0), h_const).energy > 0
            ),
            "invariance:quad_pair_swap_symmetry_law": lambda fn: (
                fn((3, 1), (1, 5), h_pos_dep).energy == fn((1, 5), (3, 1), h_pos_dep).energy
                and fn((3, 1), (1, 5), h_pos_dep).mean == fn((1, 5), (3, 1), h_pos_dep).mean
            ),
        },
        {
            "axis:hessian_pair_polarity": (
                "first_moment_only_energy_impostor",
                lambda xi, xj, h: (
                    lambda v: pa.HomophilyVerdict(
                        mean=v.mean,
                        difference=v.difference,
                        energy=Fraction(0),
                        sym2=v.sym2,
                    )
                )(pa.homophily_energy(xi, xj, h)),
            ),
            "invariance:quad_pair_swap_symmetry_law": (
                "left_endpoint_hessian_anchor_impostor",
                lambda xi, xj, h: pa.homophily_energy(
                    xi, xj, (h(pa.vector(xi)) if callable(h) else h)
                ),
            ),
        },
    )

    # 20. saddle: bundle (zero_sum_matrix_value, observation_maximin, alphabeta, guarded_or_rescue, corridor_desirability_witness, team_coupling_bellman_defect)
    tree_saddle = ("max", (("L", ("min", (("l", 3), ("r", 5)))), ("R", ("min", (("l", 2), ("r", 9))))))
    borr_masks = (0b1011, 0b1100, 0b0110)
    borr_good_w = (0b1001, 0b0100, 0b0010)
    borr_incomp_w = (0b0100, 0b0010, 0b1001)
    p_ii_pert = (
        (0, Fraction(3, 4), 0, 0, 0),
        (Fraction(1, 2), 0, Fraction(1, 2), 0, 0),
        (0, Fraction(1, 2), 0, Fraction(1, 2), 0),
        (0, 0, Fraction(1, 2), 0, Fraction(1, 2)),
        (0, 0, 0, Fraction(1, 2), 0),
    )
    p_ib_pert = ((Fraction(1, 4), 0), (0, 0), (0, 0), (0, 0), (0, Fraction(1, 2)))

    harnesses["saddle"] = (
        (
            pa.zero_sum_matrix_value,
            pa.observation_maximin,
            pa.alphabeta,
            pa.guarded_or_rescue,
            pa.corridor_desirability_witness,
            pa.team_coupling_bellman_defect,
        ),
        {
            "axis:equilibrium_regime": lambda b: (
                b[0](((3, 1), (2, 0))).value == Fraction(1)
                and b[0](((1, -1), (-1, 1))).value == Fraction(0)
                and b[1](
                    ("s0", "s1"),
                    ("a0", "a1"),
                    {("s0", "a0"): 1, ("s0", "a1"): 0, ("s1", "a0"): 0, ("s1", "a1"): 1},
                    {"s0": "same", "s1": "same"},
                )
                < b[1](
                    ("s0", "s1"),
                    ("a0", "a1"),
                    {("s0", "a0"): 1, ("s0", "a1"): 0, ("s1", "a0"): 0, ("s1", "a1"): 1},
                    {"s0": "s0", "s1": "s1"},
                )
            ),
            "axis:guarded_or_rescue_regime": lambda b: (
                pa.borromean_trios(borr_masks) == ((0, 1, 2),)
                and b[3](borr_masks, borr_good_w, borr_good_w, 4).rescued is True
                and b[3](borr_masks, borr_incomp_w, borr_incomp_w, 4).rescued is False
                and b[3](borr_masks, (0, 0, 0), (0, 0, 0), 4).rescued is False
            ),
            "axis:team_bellman_regime": lambda b: (
                b[4](7, Fraction(4, 5), (1, 1))[0].bellman_residual == (0, 0, 0, 0, 0)
                and b[5](
                    p_ii_pert,
                    p_ib_pert,
                    Fraction(4, 5),
                    b[4](7, Fraction(4, 5), (1, 1))[0].composed_z_i,
                    b[4](7, Fraction(4, 5), (1, 1))[0].composed_z_b,
                ).superposition_broken
                is True
            ),
            "invariance:saddle_alphabeta_pruning_law": lambda b: (
                b[2](tree_saddle)[0] == pa.minimax(tree_saddle)
            ),
            "invariance:saddle_desirability_superposition_law": lambda b: (
                b[4](7, Fraction(4, 5), (1, 1))[1]
                == (Fraction(4, 17), Fraction(8, 25), Fraction(1, 2), Fraction(17, 25), Fraction(13, 17))
            ),
        },
        {
            "axis:equilibrium_regime": (
                "pure_maximin_for_mixed_game_impostor",
                (
                    lambda mtx: pa.MatrixGameVerdict(
                        value=max(min(pa.q(v) for v in row) for row in mtx),
                        row_strategy=(Fraction(1), Fraction(0)),
                        column_strategy=(Fraction(1), Fraction(0)),
                    ),
                    pa.observation_maximin,
                    pa.alphabeta,
                    pa.guarded_or_rescue,
                    pa.corridor_desirability_witness,
                    pa.team_coupling_bellman_defect,
                ),
            ),
            "axis:guarded_or_rescue_regime": (
                "passive_union_incompetent_or_impostor",
                (
                    pa.zero_sum_matrix_value,
                    pa.observation_maximin,
                    pa.alphabeta,
                    lambda masks, writes, prot, ub: pa.OrRescueVerdict(
                        covers=True,
                        leaks=(),
                        rescued=True,
                    ),
                    pa.corridor_desirability_witness,
                    pa.team_coupling_bellman_defect,
                ),
            ),
            "axis:team_bellman_regime": (
                "team_perturbation_blind_bellman_impostor",
                (
                    pa.zero_sum_matrix_value,
                    pa.observation_maximin,
                    pa.alphabeta,
                    pa.guarded_or_rescue,
                    pa.corridor_desirability_witness,
                    lambda pii_c, pib_c, gam, zi, zb: pa.TeamDesirabilityDefect(
                        bellman_defect=tuple(Fraction(0) for _ in zi),
                        defect_l2_sq=Fraction(0),
                        true_coupled_z_i=pa.vector(zi),
                        desirability_shift=tuple(Fraction(0) for _ in zi),
                        superposition_broken=False,
                    ),
                ),
            ),
            "invariance:saddle_alphabeta_pruning_law": (
                "first_leaf_greedy_pruning_impostor",
                (
                    pa.zero_sum_matrix_value,
                    pa.observation_maximin,
                    lambda node: (Fraction(9), 1),
                    pa.guarded_or_rescue,
                    pa.corridor_desirability_witness,
                    pa.team_coupling_bellman_defect,
                ),
            ),
            "invariance:saddle_desirability_superposition_law": (
                "naive_policy_blending_desirability_impostor",
                (
                    pa.zero_sum_matrix_value,
                    pa.observation_maximin,
                    pa.alphabeta,
                    pa.guarded_or_rescue,
                    lambda length=7, gamma=Fraction(4, 5), weights=(1, 1): (
                        pa.corridor_desirability_witness(length, gamma, weights)[0],
                        tuple(Fraction(1, 2) for _ in range(length - 2)),
                    ),
                    pa.team_coupling_bellman_defect,
                ),
            ),
        },
    )

    # 21. cgr: bundle (defect_decomposition, multiscale_defect_telescope, clumping_covariance)
    pi_cgr = ((Fraction(1, 2), Fraction(1, 2), 0), (0, 0, 1))
    lam_cgr_a = ((1, 0), (1, 0), (0, 1))
    lam_cgr_b = ((2, 0), (0, 0), (0, 1))  # also satisfies pi_cgr @ lam_cgr_b == I_2!
    phi_lump = ((Fraction(1, 2), Fraction(1, 4), 0), (Fraction(1, 4), Fraction(1, 2), 0), (0, 0, 1))
    phi_disp = ((Fraction(4, 5), Fraction(1, 5), 0), (0, Fraction(1, 2), 0), (0, 0, 1))
    phi_mac_exact = ((Fraction(3, 4), 0), (0, 1))
    phi_mac_biased = ((Fraction(1, 2), 0), (0, 1))
    pi_stage2 = ((Fraction(1, 2), Fraction(1, 2)),)
    phi_stage2 = ((Fraction(7, 8),),)

    harnesses["cgr"] = (
        (pa.defect_decomposition, pa.multiscale_defect_telescope, pa.clumping_covariance),
        {
            "axis:fibre_dispersion_regime": lambda b: (
                b[0](pi_cgr, lam_cgr_a, phi_lump, phi_mac_exact).lumpable is True
                and b[0](pi_cgr, lam_cgr_a, phi_disp, phi_mac_exact).lumpable is False
            ),
            "axis:macro_bias_regime": lambda b: (
                pa.is_zero(b[0](pi_cgr, lam_cgr_a, phi_lump, phi_mac_exact).bias) is True
                and pa.is_zero(b[0](pi_cgr, lam_cgr_a, phi_lump, phi_mac_biased).bias) is False
            ),
            "axis:covariance_clumping_regime": lambda b: (
                b[2](((2, 1), (2, 1)), ((2, 0), (0, 1))).trace_m_sigma == Fraction(0)
                and b[2](((1, 0), (3, 2)), ((2, 0), (0, 1))).trace_m_sigma == Fraction(3)
            ),
            "invariance:cgr_lumpable_section_law": lambda b: (
                b[0](pi_cgr, lam_cgr_a, phi_lump, phi_mac_exact).induced_macro
                == b[0](pi_cgr, lam_cgr_b, phi_lump, phi_mac_exact).induced_macro
            ),
            "invariance:cgr_multiscale_telescoping_law": lambda b: (
                pa.madd(
                    b[1]([pi_cgr, pi_stage2], [phi_disp, phi_mac_biased, phi_stage2]).telescoped_terms[0],
                    b[1]([pi_cgr, pi_stage2], [phi_disp, phi_mac_biased, phi_stage2]).telescoped_terms[1],
                )
                == b[1]([pi_cgr, pi_stage2], [phi_disp, phi_mac_biased, phi_stage2]).composite_defect
            ),
        },
        {
            "axis:fibre_dispersion_regime": (
                "dispersion_dropping_closure_impostor",
                (
                    lambda pi, sec, pmic, pmac: (
                        lambda v: pa.DefectDecomposition(
                            defect=v.bias,
                            bias=v.bias,
                            dispersion=pa.zeros(*pa.shape(v.dispersion)),
                            induced_macro=v.induced_macro,
                            lumpable=True,
                        )
                    )(pa.defect_decomposition(pi, sec, pmic, pmac)),
                    pa.multiscale_defect_telescope,
                    pa.clumping_covariance,
                ),
            ),
            "axis:macro_bias_regime": (
                "macro_bias_zeroing_impostor",
                (
                    lambda pi, sec, pmic, pmac: (
                        lambda v: pa.DefectDecomposition(
                            defect=v.dispersion,
                            bias=pa.zeros(*pa.shape(v.bias)),
                            dispersion=v.dispersion,
                            induced_macro=v.induced_macro,
                            lumpable=v.lumpable,
                        )
                    )(pa.defect_decomposition(pi, sec, pmic, pmac)),
                    pa.multiscale_defect_telescope,
                    pa.clumping_covariance,
                ),
            ),
            "axis:covariance_clumping_regime": (
                "mean_field_zero_covariance_impostor",
                (
                    pa.defect_decomposition,
                    pa.multiscale_defect_telescope,
                    lambda pts, m: (
                        lambda v: pa.ClumpingVerdict(
                            mean_of_quadratic=v.quadratic_of_mean,
                            quadratic_of_mean=v.quadratic_of_mean,
                            trace_m_sigma=Fraction(0),
                        )
                    )(pa.clumping_covariance(pts, m)),
                ),
            ),
            "invariance:cgr_lumpable_section_law": (
                "section_sensitive_induced_macro_impostor",
                (
                    lambda pi, sec, pmic, pmac: (
                        lambda v: pa.DefectDecomposition(
                            defect=v.defect,
                            bias=v.bias,
                            dispersion=v.dispersion,
                            induced_macro=pa.madd(
                                v.induced_macro,
                                ((pa.q(sec[0][0]) - Fraction(1), Fraction(0)), (Fraction(0), Fraction(0))),
                            ),
                            lumpable=v.lumpable,
                        )
                    )(pa.defect_decomposition(pi, sec, pmic, pmac)),
                    pa.multiscale_defect_telescope,
                    pa.clumping_covariance,
                ),
            ),
            "invariance:cgr_multiscale_telescoping_law": (
                "unsandwiched_stage_defect_impostor",
                (
                    pa.defect_decomposition,
                    lambda projs, dyns, sections=None: (
                        lambda v: pa.MultiscaleTelescopeVerdict(
                            composite_projection=v.composite_projection,
                            composite_defect=v.composite_defect,
                            stage_defects=v.stage_defects,
                            telescoped_terms=(
                                pa.zeros(*pa.shape(v.composite_defect)),
                                pa.zeros(*pa.shape(v.composite_defect)),
                            ),
                            stage_frob_sq=v.stage_frob_sq,
                            composite_frob_sq=v.composite_frob_sq,
                            stage_decompositions=v.stage_decompositions,
                            composite_decomposition=v.composite_decomposition,
                        )
                    )(pa.multiscale_defect_telescope(projs, dyns, sections=sections)),
                    pa.clumping_covariance,
                ),
            ),
        },
    )

    return harnesses


def verify_registry_necessity_and_impostor_separation() -> ImpostorSeparationReport:
    """Verify constructive necessity and impostor separation across all 21 QSD operators.

    For every canonical operator (`21/21`), every registered `ContrastAxis`, every
    registered `InvarianceObligation`, and every registered `RelationObligation`:
    1. Verifies that the QSD reference evaluator satisfies 100% of registered obligations.
    2. Constructs an explicit executable impostor `O_tilde != O` for that specific
       obligation and verifies both:
       - `passes_when_omitted == True`: `O_tilde` passes every other obligation for `O`;
       - `refuted_when_retained == True`: `O_tilde` fails the target obligation itself.
    3. Exhibits the multi-axis compositional XOR boundary showing why joint multi-operator
       Cartesian product grids (`derive_grid`) are required beyond 1D marginals.
    """

    canonical_ops = tuple(load_canonical_sorts()["$defs"]["operator"]["enum"])
    harnesses = _build_operator_harnesses()
    if set(harnesses) != set(canonical_ops):
        raise UnderivableScopeError(
            f"Impostor harnesses {sorted(harnesses)} do not match canonical operators {sorted(canonical_ops)}"
        )

    entries: list[ImpostorSeparationEntry] = []
    all_true_ok = True
    all_sep_ok = True
    axis_cnt = 0
    inv_cnt = 0
    rel_cnt = 0

    for op in canonical_ops:
        true_impl, checks, impostors = harnesses[op]
        op_axes = OPERATOR_AXES[op] or ()
        op_invs = derive_invariance_obligations((op,))
        op_rels = derive_relation_obligations((op,))

        expected_obligations: list[tuple[str, str]] = []
        for ax in op_axes:
            expected_obligations.append(("contrast_axis", f"axis:{ax.name}"))
            axis_cnt += 1
        for inv in op_invs:
            expected_obligations.append(("invariance", f"invariance:{inv.law_id}"))
            inv_cnt += 1
        for rel in op_rels:
            expected_obligations.append(("relation", f"relation:{rel.law_id}"))
            rel_cnt += 1

        expected_ids = [oid for _, oid in expected_obligations]
        if set(checks) != set(expected_ids) or set(impostors) != set(expected_ids):
            raise AssertionError(
                f"Operator {op!r} harness obligations {sorted(checks)} disagree with registry {sorted(expected_ids)}"
            )

        for oid in expected_ids:
            if not bool(checks[oid](true_impl)):
                all_true_ok = False
                raise AssertionError(f"Reference kernel for {op!r} failed its own obligation {oid!r}")

        for ob_kind, target_oid in expected_obligations:
            imp_name, imp_impl = impostors[target_oid]
            refuted_on_target = not bool(checks[target_oid](imp_impl))
            passes_others = all(
                bool(checks[other_oid](imp_impl))
                for other_oid in expected_ids
                if other_oid != target_oid
            )
            if not (passes_others and refuted_on_target):
                all_sep_ok = False
                raise AssertionError(
                    f"Impostor {imp_name!r} for ({op!r}, {target_oid!r}) failed separation: "
                    f"passes_when_omitted={passes_others}, refuted_when_retained={refuted_on_target}"
                )
            entries.append(
                ImpostorSeparationEntry(
                    operator=op,
                    obligation_kind=ob_kind,
                    obligation_id=target_oid,
                    impostor_name=imp_name,
                    passes_when_omitted=passes_others,
                    refuted_when_retained=refuted_on_target,
                )
            )

    # Compositional parity witness: on 2 axes (closure_support x polarity), a joint-corner
    # parity flip agrees on both 1D axis slices anchored at ("present", "pos") yet is
    # refuted by the 4-cell Cartesian product `derive_grid(("Cl", "neg"), 0, 0)`.
    prod_grid = derive_grid(("Cl", "neg"), 0, 0)
    true_joint = lambda cs, pol: (cs == "present") ^ (pol == "neg")  # noqa: E731
    corner_impostor = lambda cs, pol: (  # noqa: E731
        not true_joint(cs, pol) if (cs == "absent" and pol == "neg") else true_joint(cs, pol)
    )
    agrees_on_1d_slices = (
        all(corner_impostor(cs, "pos") == true_joint(cs, "pos") for cs in ("present", "absent"))
        and all(corner_impostor("present", pol) == true_joint("present", pol) for pol in ("pos", "neg"))
    )
    caught_on_product_grid = any(
        corner_impostor(dict(c.values)["closure_support"], dict(c.values)["polarity"])
        != true_joint(dict(c.values)["closure_support"], dict(c.values)["polarity"])
        for c in prod_grid
    )
    xor_verified = bool(agrees_on_1d_slices and caught_on_product_grid)

    return ImpostorSeparationReport(
        operators_verified=canonical_ops,
        axis_count=axis_cnt,
        invariance_count=inv_cnt,
        relation_count=rel_cnt,
        total_obligations_verified=len(entries),
        entries=tuple(entries),
        all_true_kernels_pass=all_true_ok,
        all_impostors_separated=all_sep_ok,
        compositional_xor_requires_product_grid=xor_verified,
    )


# ---------------------------------------------------------------------------
# Context-Conditioned Fiber Dispositions & Axis-Admission Moving-Witness Bar
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ContrastFiberDispositionRule:
    """Context-conditioned law governing whether flipping a ContrastAxis value pair
    produces an operative MOVE, a law-required HOLD, coverage-only non-operativity,
    or a typed non-comparable carrier boundary."""

    rule_id: str
    axis: str
    value_pair: tuple[str, str]
    carrier_sort: str
    observable_sort: str
    conditions: tuple[tuple[str, tuple[str, ...]], ...]
    disposition: str
    relation: str | None
    owning_law_ids: tuple[str, ...]


CONTRAST_FIBER_DISPOSITION_RULES: tuple[ContrastFiberDispositionRule, ...] = (
    ContrastFiberDispositionRule(
        rule_id="neg_polarity_contrast_law:supported_move",
        axis="polarity",
        value_pair=("pos", "neg"),
        carrier_sort="signed_horn_query",
        observable_sort="policy_label",
        conditions=(("closure_support", ("present",)),),
        disposition="operative_MOVE",
        relation="MOVE",
        owning_law_ids=("neg_polarity_contrast_law",),
    ),
    ContrastFiberDispositionRule(
        rule_id="neg_polarity_contrast_law:unsupported_open_hold",
        axis="polarity",
        value_pair=("pos", "neg"),
        carrier_sort="signed_horn_query",
        observable_sort="policy_label",
        conditions=(("closure_support", ("absent",)), ("policy_partition", ("open_ternary",))),
        disposition="law_required_HOLD",
        relation="HOLD",
        owning_law_ids=("neg_polarity_contrast_law", "pol_partition_contrast_law"),
    ),
    ContrastFiberDispositionRule(
        rule_id="pol_partition_contrast_law:settled_hold",
        axis="policy_partition",
        value_pair=("closed_binary", "open_ternary"),
        carrier_sort="horn_closure_query",
        observable_sort="policy_label",
        conditions=(("closure_truth_state", ("positive_entailed", "negative_entailed")),),
        disposition="law_required_HOLD",
        relation="HOLD",
        owning_law_ids=("pol_partition_contrast_law",),
    ),
    ContrastFiberDispositionRule(
        rule_id="pol_partition_contrast_law:unsettled_move",
        axis="policy_partition",
        value_pair=("closed_binary", "open_ternary"),
        carrier_sort="horn_closure_query",
        observable_sort="policy_label",
        conditions=(("closure_truth_state", ("unsettled",)),),
        disposition="operative_MOVE",
        relation="MOVE",
        owning_law_ids=("pol_partition_contrast_law",),
    ),
    ContrastFiberDispositionRule(
        rule_id="compare_direction_contrast_law:gt_lt_move",
        axis="comparison_direction",
        value_pair=("gt", "lt"),
        carrier_sort="order_relation",
        observable_sort="boolean_truth",
        conditions=(("comparison_state", ("gt", "lt")),),
        disposition="operative_MOVE",
        relation="MOVE",
        owning_law_ids=("compare_direction_contrast_law",),
    ),
    ContrastFiberDispositionRule(
        rule_id="compare_direction_contrast_law:gt_lt_hold",
        axis="comparison_direction",
        value_pair=("gt", "lt"),
        carrier_sort="order_relation",
        observable_sort="boolean_truth",
        conditions=(("comparison_state", ("eq", "unknown")),),
        disposition="law_required_HOLD",
        relation="HOLD",
        owning_law_ids=("compare_direction_contrast_law",),
    ),
    ContrastFiberDispositionRule(
        rule_id="compare_direction_contrast_law:gt_ge_move_on_eq",
        axis="comparison_direction",
        value_pair=("gt", "ge"),
        carrier_sort="order_relation",
        observable_sort="boolean_truth",
        conditions=(("comparison_state", ("eq",)),),
        disposition="operative_MOVE",
        relation="MOVE",
        owning_law_ids=("compare_direction_contrast_law",),
    ),
    ContrastFiberDispositionRule(
        rule_id="compare_direction_contrast_law:gt_ge_hold_off_eq",
        axis="comparison_direction",
        value_pair=("gt", "ge"),
        carrier_sort="order_relation",
        observable_sort="boolean_truth",
        conditions=(("comparison_state", ("gt", "lt", "unknown")),),
        disposition="law_required_HOLD",
        relation="HOLD",
        owning_law_ids=("compare_direction_contrast_law",),
    ),
    ContrastFiberDispositionRule(
        rule_id="disj_role_contrast_law:licensed_excluded_move",
        axis="disjunct_role",
        value_pair=("licensed", "excluded"),
        carrier_sort="finite_disjunction",
        observable_sort="boolean_truth",
        conditions=(("branch_carrier_state", ("nonempty",)),),
        disposition="operative_MOVE",
        relation="MOVE",
        owning_law_ids=("disj_role_contrast_law",),
    ),
    ContrastFiberDispositionRule(
        rule_id="disj_role_contrast_law:excluded_unresolved_hold",
        axis="disjunct_role",
        value_pair=("excluded", "unresolved"),
        carrier_sort="finite_disjunction",
        observable_sort="boolean_truth",
        conditions=(("branch_carrier_state", ("nonempty",)),),
        disposition="law_required_HOLD",
        relation="HOLD",
        owning_law_ids=("disj_role_contrast_law",),
    ),
    ContrastFiberDispositionRule(
        rule_id="exists_witness_cardinality_contrast_law:one_many_coverage",
        axis="witness_cardinality",
        value_pair=("one", "many"),
        carrier_sort="finite_set_existence",
        observable_sort="boolean_truth",
        conditions=(),
        disposition="coverage_only_contextual_nonoperative",
        relation=None,
        owning_law_ids=("exists_witness_cardinality_contrast_law",),
    ),
    ContrastFiberDispositionRule(
        rule_id="compare_carrier_kind_contrast_law:typed_non_comparable",
        axis="carrier_kind",
        value_pair=("ordering", "quantity"),
        carrier_sort="order_relation_facet_pair",
        observable_sort="typed_disposition",
        conditions=(),
        disposition="typed_non_comparable",
        relation=None,
        owning_law_ids=("compare_carrier_kind_contrast_law",),
    ),
)


def resolve_fiber_disposition(
    axis: str,
    left_value: str,
    right_value: str,
    context: dict[str, str] | None = None,
) -> ContrastFiberDispositionRule:
    """Resolve the exact context-conditioned disposition (`operative_MOVE`,
    `law_required_HOLD`, `coverage_only_contextual_nonoperative`, or
    `typed_non_comparable`) for a ContrastAxis value pair under `context`."""

    ctx = dict(context or {})
    pair_norm = {str(left_value), str(right_value)}
    matches: list[ContrastFiberDispositionRule] = []
    for rule in CONTRAST_FIBER_DISPOSITION_RULES:
        if rule.axis != axis or set(rule.value_pair) != pair_norm:
            continue
        if all(ctx.get(k) in allowed for k, allowed in rule.conditions):
            matches.append(rule)
    if len(matches) != 1:
        raise ValueError(
            f"Expected unique fiber disposition for axis={axis!r}, pair=({left_value!r}, {right_value!r}), "
            f"context={ctx!r}; matched {[m.rule_id for m in matches]}"
        )
    return matches[0]


def verify_axis_admission_bar() -> tuple[bool, tuple[str, ...]]:
    """Verify the Axis-Admission Moving-Witness Bar across all single-operator ContrastAxes:
    every admitted ContrastAxis in `OPERATOR_AXES` must separate its canonical kernel from
    an axis-blind impostor via an executable moving witness (`passes_when_omitted` and
    `refuted_when_retained`), while contextual axes are covered by `RELATION_OBLIGATIONS`."""

    report = verify_registry_necessity_and_impostor_separation()
    verified_axes = {
        e.obligation_id.split(":", 1)[1]
        for e in report.entries
        if e.obligation_kind == "contrast_axis"
        and e.passes_when_omitted
        and e.refuted_when_retained
    }
    registered_axes = {
        ax.name
        for axes in OPERATOR_AXES.values()
        if axes is not None
        for ax in axes
    }
    missing = tuple(sorted(registered_axes - verified_axes))
    return (len(missing) == 0), missing


# ---------------------------------------------------------------------------
# Import-Time Completeness & 1-to-1 Schema Consistency Assertions
# ---------------------------------------------------------------------------

_sorts_doc = load_canonical_sorts()
_schema_ops = set(_sorts_doc["$defs"]["operator"]["enum"])
_schema_factors = set(_sorts_doc["$defs"]["factor"]["enum"])
_schema_law_forms = set(_sorts_doc["$defs"]["law_form"]["enum"])

if set(OPERATOR_AXES) != _schema_ops:
    raise AssertionError(
        f"OPERATOR_AXES keys {sorted(OPERATOR_AXES)} disagree with sorts.json {sorted(_schema_ops)}"
    )
if set(OPERATOR_LAW_FORMS) != _schema_ops:
    raise AssertionError(
        f"OPERATOR_LAW_FORMS keys {sorted(OPERATOR_LAW_FORMS)} disagree with sorts.json {sorted(_schema_ops)}"
    )

_seen_axis_owners: dict[str, str] = {}
for _op_name, _op_axes in OPERATOR_AXES.items():
    if _op_axes is None:
        raise AssertionError(f"Operator {_op_name!r} has None axes")
    for _ax in _op_axes:
        if _ax.name not in _schema_factors:
            raise AssertionError(f"ContrastAxis {_ax.name!r} on {_op_name!r} missing from sorts.json factor enum")
        if _ax.name in _seen_axis_owners and _seen_axis_owners[_ax.name] != _op_name:
            raise AssertionError(
                f"Axis name collision on {_ax.name!r} between {_seen_axis_owners[_ax.name]!r} and {_op_name!r}"
            )
        _seen_axis_owners[_ax.name] = _op_name

for _ctx_ops, _ctx_axes in CONTEXTUAL_AXES:
    for _ax in _ctx_axes:
        if _ax.name not in _schema_factors:
            raise AssertionError(f"Contextual ContrastAxis {_ax.name!r} missing from sorts.json factor enum")

for _op_name, _forms in OPERATOR_LAW_FORMS.items():
    for _lf in _forms:
        if _lf not in _schema_law_forms:
            raise AssertionError(f"Law form {_lf!r} on {_op_name!r} missing from sorts.json law_form enum")

_law_ids = {c.law_id for c in INVARIANCE_LAW_CLAUSES}
_ob_ids = {o.law_id for o in INVARIANCE_OBLIGATIONS}
if _law_ids != _ob_ids or len(_law_ids) != len(INVARIANCE_LAW_CLAUSES):
    raise AssertionError("InvarianceLawClause and InvarianceObligation law_ids must match 1-to-1")

_rel_clause_ids = {c.law_id for c in RELATION_LAW_CLAUSES}
_rel_ob_ids = {o.law_id for o in RELATION_OBLIGATIONS}
if _rel_clause_ids != _rel_ob_ids or len(_rel_clause_ids) != len(RELATION_LAW_CLAUSES):
    raise AssertionError("RelationLawClause and RelationObligation law_ids must match 1-to-1")

from .registry import CANONICAL_OPERATOR_LAW_FORMS as _REG_LAW_FORMS
if OPERATOR_LAW_FORMS != _REG_LAW_FORMS:
    raise AssertionError("OPERATOR_LAW_FORMS in cells.py disagrees with CANONICAL_OPERATOR_LAW_FORMS in registry.py")

_empty_ops = {op for op, ax in OPERATOR_AXES.items() if ax == ()}
_accounted_ops = {o.operator for o in INVARIANCE_OBLIGATIONS} | {o.operator for o in RELATION_OBLIGATIONS}
if _empty_ops - _accounted_ops:
    raise AssertionError(f"Unaccounted empty-axis operator(s): {sorted(_empty_ops - _accounted_ops)}")
