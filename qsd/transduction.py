# Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
# Licensed under the BSD 3-Clause License with Explicit Patent Reservation (no patent license granted); see ../LICENSE.

"""Transduction Equivalence (`D o N_theta`), the 6-Stage Differential Intake Cascade
(`T -> A -> K -> O -> R -> S`), and the Developmental `BUILD -> EXPRESS` Pedagogy.

Provides executable, domain-neutral formalizations of:
1. **Operational Equivalence & The Three-Way `D o N_theta` Routing Theorem:**
   - Separates `"surface_dial"` (`D(N_theta(G)) ==_op G`), `"theta_op_factor"` (`G` varies
     within `sorts.json` vocabulary, e.g., closure-inert distractor load), and
     `"candidate_operation"` (vocabulary absent from `sorts.json` or oracle law violated);
   - Includes `inert_load_routing_witness()` proving constructively why oracle label
     invariance is strictly weaker than operational equivalence.
2. **Stratified 8-Class Residual Taxonomy & `T -> A -> K -> O -> R -> S` Intake Cascade:**
   - Evaluates strata bottom-up into `untyped_at_effort` (requiring explicit `EffortDeclaration`),
     `algebra_gap`, `kernel_gap` (via live `qsd.registry.lookup`), `corpus_defect` vs.
     `proposed_corpus_defect` (provenance-keyed faithfulness limit), `reach_gap`, `dial_gap`,
     and `target_certified`;
   - Verifies non-circular `TargetCertificate` records by live re-execution and checks
     `verify_intake_completeness` (third instance of `CompletenessRelativeToClass`).
3. **Developmental `BUILD -> EXPRESS` Schedule & Output-Policy Conflict Capacity Law:**
   - Evaluates round exit status (`expressed`, `computed_unexpressed`, `readout_recomputes`,
     `unbuilt`) under `transfer_separation` and `build_readout_separation`;
   - Detects unkeyed output-policy collisions over shared internal closures (`detect_policy_conflict`).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Iterable, Mapping, Sequence

from .cells import load_canonical_sorts
from .epoch_i import Atom, Rule, apply_policy, closure
from .pointer_action import q
from .registry import lookup


class TransductionRoutingError(ValueError):
    """Raised when an intake record, effort declaration, or target certificate is malformed."""


VARIATION_ROUTES = ("surface_dial", "theta_op_factor", "candidate_operation")

INTAKE_RESIDUAL_CLASSES = (
    "target_certified",
    "dial_gap",
    "reach_gap",
    "kernel_gap",
    "algebra_gap",
    "corpus_defect",
    "proposed_corpus_defect",
    "untyped_at_effort",
)

ROUND_EXIT_STATES = (
    "expressed",
    "computed_unexpressed",
    "readout_recomputes",
    "unbuilt",
)


# ---------------------------------------------------------------------------
# 1. Operational Equivalence & Three-Way D o N_theta Routing Theorem
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class OperationalStructure:
    """Canonical representation of an owned QSD operational instance `G`."""

    operators: tuple[str, ...]
    carrier: str
    facet: str
    derived_signature: Any
    oracle_verdict: Any
    contrast_signature: tuple[tuple[str, Any], ...] = ()
    active_factors: tuple[tuple[str, Any], ...] = ()
    law_preserved: bool = True


def operationally_equivalent(left: OperationalStructure, right: OperationalStructure) -> bool:
    """True iff `left` and `right` have identical operator typing, derived object, verdict,
    contrast movement, and operational factor coordinates (`G_1 ==_op G_2`)."""

    return (
        left.operators == right.operators
        and left.carrier == right.carrier
        and left.facet == right.facet
        and left.derived_signature == right.derived_signature
        and left.oracle_verdict == right.oracle_verdict
        and left.contrast_signature == right.contrast_signature
        and left.active_factors == right.active_factors
        and left.law_preserved
        and right.law_preserved
    )


def _valid_in_sorts(struct: OperationalStructure, sorts_defs: Mapping[str, Any]) -> bool:
    ops = set(sorts_defs["operator"]["enum"])
    carriers = set(sorts_defs["value_type"]["enum"])
    factors = set(sorts_defs["factor"]["enum"])
    if not struct.operators or any(op not in ops for op in struct.operators):
        return False
    if struct.carrier not in carriers:
        return False
    if any(fac_name not in factors for fac_name, _ in struct.active_factors):
        return False
    return True


def classify_variation(
    base: OperationalStructure,
    reclaimed: OperationalStructure,
    *,
    sorts_defs: Mapping[str, Any] | None = None,
) -> str:
    """Three-way `D o N_theta` boundary router:
    - `'surface_dial'`: vocabulary valid, law preserved, and `reclaimed ==_op base`;
    - `'theta_op_factor'`: vocabulary valid and law preserved, but `reclaimed !=_op base`;
    - `'candidate_operation'`: vocabulary absent from `sorts.json` or governing law violated.
    """

    defs = sorts_defs if sorts_defs is not None else load_canonical_sorts()["$defs"]
    if not _valid_in_sorts(base, defs):
        raise TransductionRoutingError("Base OperationalStructure must validate against sorts.json")
    if not reclaimed.law_preserved or not _valid_in_sorts(reclaimed, defs):
        return "candidate_operation"
    if reclaimed.operators != base.operators or reclaimed.carrier != base.carrier:
        return "theta_op_factor"
    if operationally_equivalent(base, reclaimed):
        return "surface_dial"
    return "theta_op_factor"


def inert_load_routing_witness() -> dict[str, Any]:
    """Constructive witness of Audit Finding F1:
    Adding closure-inert distractor facts leaves `oracle_verdict` unchanged (`'True' == 'True'`),
    yet changes the operational structure (`derived_signature` and `premise_load`), routing to
    `'theta_op_factor'` rather than `'surface_dial'`."""

    f_core = Atom("signal", ("cell_0",))
    rule = Rule((Atom("signal", ("?x",)),), Atom("active", ("?x",)))
    query = Atom("active", ("cell_0",))
    distractors = (Atom("inert_a", ("cell_1",)), Atom("inert_b", ("cell_2",)))

    cl_base = closure((f_core,), (rule,))
    cl_loaded = closure((f_core, *distractors), (rule,))
    lbl_base = apply_policy(cl_base, query, mode="open_ternary")
    lbl_loaded = apply_policy(cl_loaded, query, mode="open_ternary")

    g_base = OperationalStructure(
        operators=("Cl", "pol"),
        carrier="atom",
        facet="horn/least_fixed_point",
        derived_signature=cl_base,
        oracle_verdict=lbl_base,
        active_factors=(("closure_support", "present"),),
    )
    g_loaded = OperationalStructure(
        operators=("Cl", "pol"),
        carrier="atom",
        facet="horn/least_fixed_point",
        derived_signature=cl_loaded,
        oracle_verdict=lbl_loaded,
        active_factors=(("closure_support", "present"),),
    )
    g_rephrased = OperationalStructure(
        operators=("Cl", "pol"),
        carrier="atom",
        facet="horn/least_fixed_point",
        derived_signature=cl_base,
        oracle_verdict=lbl_base,
        active_factors=(("closure_support", "present"),),
    )

    return {
        "labels_identical": lbl_base == lbl_loaded == "True",
        "inert_load_route": classify_variation(g_base, g_loaded),
        "true_surface_rephrase_route": classify_variation(g_base, g_rephrased),
    }


# ---------------------------------------------------------------------------
# 2. 6-Stage Differential Intake Cascade (T -> A -> K -> O -> R -> S)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class EffortDeclaration:
    """Mandatory bounded-effort declaration accompanying `untyped_at_effort` verdicts."""

    recognizer_versions: tuple[str, ...]
    proposal_budget: int

    def __post_init__(self) -> None:
        if not self.recognizer_versions:
            raise TransductionRoutingError("EffortDeclaration requires non-empty recognizer_versions")
        if isinstance(self.proposal_budget, bool) or not isinstance(self.proposal_budget, int) or self.proposal_budget < 0:
            raise TransductionRoutingError("EffortDeclaration proposal_budget must be a non-negative int")


@dataclass(frozen=True)
class TargetCertificate:
    """Non-circular target approximation certificate validated exclusively by live re-execution."""

    stratum_id: str
    operator: str
    carrier: str
    facet: str
    execute_recipe: Callable[[], Sequence[Any]]
    expected_verdicts: tuple[Any, ...]
    surface_residuals: Mapping[str, Fraction]
    surface_tolerance: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "surface_tolerance", q(self.surface_tolerance))
        coerced = {str(k): q(v) for k, v in self.surface_residuals.items()}
        object.__setattr__(self, "surface_residuals", coerced)


def verify_target_certificate(cert: TargetCertificate) -> bool:
    """Validate `cert` by live re-executing `cert.execute_recipe()` and checking registry + tolerances."""

    matches = lookup(cert.operator, carrier=cert.carrier, facet=cert.facet, claim_bearing_only=True)
    if not matches:
        return False
    recomputed = tuple(cert.execute_recipe())
    if recomputed != cert.expected_verdicts:
        return False
    return all(val <= cert.surface_tolerance for val in cert.surface_residuals.values())


@dataclass(frozen=True)
class StratumIntakeInput:
    """Input evidence for one cartography stratum entering the `T -> A -> K -> O -> R -> S` cascade."""

    stratum_id: str
    typed: bool
    effort: EffortDeclaration | None = None
    operator: str | None = None
    carrier: str | None = None
    facet: str | None = None
    factors: tuple[str, ...] = ()
    oracle_matches_gold: bool = True
    corpus_provenance_known: bool = False
    cell_in_generator_reach: bool = True
    surface_residuals: Mapping[str, object] | None = None
    surface_tolerance: object = Fraction(1, 20)
    certificate: TargetCertificate | None = None


@dataclass(frozen=True)
class StratumDisposition:
    """Classified intake residual verdict and routing destination for one stratum."""

    stratum_id: str
    residual_class: str
    stage_decided: str
    route_destination: str
    detail: str


def classify_intake_stratum(item: StratumIntakeInput) -> StratumDisposition:
    """Evaluate the 6-stage differential intake cascade (`T -> A -> K -> O -> R -> S`) bottom-up."""

    # Stage T: Typing
    if not item.typed:
        if item.effort is None:
            raise TransductionRoutingError(
                f"Stratum {item.stratum_id!r}: untyped verdict requires mandatory EffortDeclaration"
            )
        return StratumDisposition(
            stratum_id=item.stratum_id,
            residual_class="untyped_at_effort",
            stage_decided="T",
            route_destination="residual_cluster",
            detail=f"Untyped at budget={item.effort.proposal_budget} over {item.effort.recognizer_versions}",
        )

    # Stage A: Algebra (sorts.json membership)
    defs = load_canonical_sorts()["$defs"]
    ops = set(defs["operator"]["enum"])
    carriers = set(defs["value_type"]["enum"])
    factors = set(defs["factor"]["enum"])
    missing_vocab: list[str] = []
    if item.operator not in ops:
        missing_vocab.append(f"operator:{item.operator}")
    if item.carrier not in carriers:
        missing_vocab.append(f"carrier:{item.carrier}")
    for f_name in item.factors:
        if f_name not in factors:
            missing_vocab.append(f"factor:{f_name}")
    if missing_vocab:
        return StratumDisposition(
            stratum_id=item.stratum_id,
            residual_class="algebra_gap",
            stage_decided="A",
            route_destination="candidate_operations",
            detail=f"Missing sorts.json vocabulary: {missing_vocab}",
        )

    # Stage K: Kernel registry lookup (claim-bearing only!)
    assert item.operator is not None
    entries = lookup(item.operator, carrier=item.carrier, facet=item.facet, claim_bearing_only=True)
    if not entries:
        return StratumDisposition(
            stratum_id=item.stratum_id,
            residual_class="kernel_gap",
            stage_decided="K",
            route_destination="kernel_build_queue",
            detail=f"No claim-bearing kernel entry for {(item.operator, item.carrier, item.facet)!r}",
        )

    # Stage O: Oracle adjudication (keyed on corpus provenance — Audit Finding F2)
    if not item.oracle_matches_gold:
        if item.corpus_provenance_known:
            return StratumDisposition(
                stratum_id=item.stratum_id,
                residual_class="corpus_defect",
                stage_decided="O",
                route_destination="quarantine_adjudication",
                detail="Provenance-known gold contradicts verified kernel oracle",
            )
        return StratumDisposition(
            stratum_id=item.stratum_id,
            residual_class="proposed_corpus_defect",
            stage_decided="O",
            route_destination="cartography_blind_review",
            detail="Unauthored corpus mismatch: defect vs. misparse requires blind adjudication",
        )

    # Stage R: Generator theta_op reach
    if not item.cell_in_generator_reach:
        return StratumDisposition(
            stratum_id=item.stratum_id,
            residual_class="reach_gap",
            stage_decided="R",
            route_destination="generator_reach_packet",
            detail="Cell outside registered generator theta_op coverage",
        )

    # Stage S: Surface residual & non-circular TargetCertificate re-execution
    tol = q(item.surface_tolerance)
    residuals = {str(k): q(v) for k, v in (item.surface_residuals or {}).items()}
    exceeded = {k: v for k, v in residuals.items() if v > tol}
    if exceeded:
        return StratumDisposition(
            stratum_id=item.stratum_id,
            residual_class="dial_gap",
            stage_decided="S",
            route_destination="candidate_dials",
            detail=f"Material surface residual exceeds tolerance {tol}: {exceeded}",
        )

    if item.certificate is None or not verify_target_certificate(item.certificate):
        raise TransductionRoutingError(
            f"Stratum {item.stratum_id!r} passed T..S but lacks a valid re-executable TargetCertificate"
        )
    return StratumDisposition(
        stratum_id=item.stratum_id,
        residual_class="target_certified",
        stage_decided="S",
        route_destination="certified_targets",
        detail="Re-executable TargetCertificate verified within all tolerances",
    )


def verify_intake_completeness(
    cartography_strata: Iterable[str],
    dispositions: Sequence[StratumDisposition],
) -> tuple[bool, tuple[str, ...]]:
    """Third instance of QSD relative completeness: `missing_dispositions == ()`."""

    expected = set(str(s) for s in cartography_strata)
    by_id: dict[str, StratumDisposition] = {}
    for disp in dispositions:
        if disp.residual_class not in INTAKE_RESIDUAL_CLASSES:
            raise TransductionRoutingError(f"Unknown residual class {disp.residual_class!r}")
        if disp.stratum_id in by_id:
            raise TransductionRoutingError(f"Duplicate disposition for stratum {disp.stratum_id!r}")
        by_id[disp.stratum_id] = disp
    missing = tuple(sorted(expected - set(by_id)))
    return (len(missing) == 0), missing


# ---------------------------------------------------------------------------
# 3. Developmental BUILD -> EXPRESS Schedule & Output-Policy Capacity Law
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DevelopmentalRound:
    """One round in the alternating `BUILD -> EXPRESS` developmental trajectory."""

    round_id: str
    antichain_nodes: tuple[str, ...]
    cross_region_transfer: bool
    stationary_geometry_expressed: bool
    readout_recomputes: bool = False


def evaluate_round_status(rnd: DevelopmentalRound) -> str:
    """Classify a `DevelopmentalRound` under `transfer_separation` and `build_readout_separation`."""

    if not rnd.cross_region_transfer:
        return "unbuilt"
    if rnd.readout_recomputes:
        return "readout_recomputes"
    if not rnd.stationary_geometry_expressed:
        return "computed_unexpressed"
    return "expressed"


@dataclass(frozen=True)
class PolicyConflictVerdict:
    """Diagnosis of output-policy collisions over shared internal geometric states."""

    has_unkeyed_conflict: bool
    conflicting_states: tuple[Any, ...]
    resolved_when_keyed: bool


def detect_policy_conflict(
    observations: Iterable[tuple[Any, str, str]],
) -> PolicyConflictVerdict:
    """Given `(internal_state, policy_mode, target_label)` triples, check whether omitting
    `policy_mode` forces a deterministic readout collision on identical internal states,
    and whether retaining `(internal_state, policy_mode)` restores single-valuedness."""

    unkeyed: dict[Any, set[str]] = {}
    keyed: dict[tuple[Any, str], set[str]] = {}
    for state, mode, label in observations:
        unkeyed.setdefault(state, set()).add(str(label))
        keyed.setdefault((state, str(mode)), set()).add(str(label))

    conflicts = tuple(s for s, labels in unkeyed.items() if len(labels) > 1)
    keyed_clean = all(len(labels) == 1 for labels in keyed.values())
    return PolicyConflictVerdict(
        has_unkeyed_conflict=(len(conflicts) > 0),
        conflicting_states=conflicts,
        resolved_when_keyed=keyed_clean,
    )


# ---------------------------------------------------------------------------
# 4. Contextual Owner Rejoin, Carrier-Neutral Return Coherence, & Derivation Membrane
# ---------------------------------------------------------------------------


def rejoin_owner_complement(
    interpret: Callable[[Any], Any],
    original_complement: Any,
    actual_recovered: Any,
) -> Any | None:
    """Contextual inverse for projections that forget owner-level complement coordinates.

    Returns `original_complement` iff `actual_recovered == interpret(original_complement)`;
    otherwise returns `None` (refusing to silently overwrite a mutated downstream port).
    """

    if actual_recovered == interpret(original_complement):
        return original_complement
    return None


@dataclass(frozen=True)
class ReturnCoherenceGate:
    """Carrier-neutral four-way decomposition of transduction Gate A:
    1. `return_coherent_k0..k2`: object (`k=0`), morphism/contrast (`k=1`), and equation (`k=2`) return,
    2. `factor_realized`: forward transform exercises the claimed factor under held complement,
    3. `measured_reach`: empirical/detector round-trip `D_d(K_eta(N_theta(G))) ~= G`,
    4. `carrier_usable`: non-semantic carrier well-formedness.
    """

    return_coherent_k0: bool
    return_coherent_k1: bool
    return_coherent_k2: bool
    factor_realized: bool
    measured_reach: bool
    carrier_usable: bool

    @property
    def return_coherent_all_levels(self) -> bool:
        return bool(
            self.return_coherent_k0 and self.return_coherent_k1 and self.return_coherent_k2
        )

    @property
    def certified_semantic(self) -> bool:
        return bool(
            self.return_coherent_all_levels and self.factor_realized and self.measured_reach
        )


@dataclass(frozen=True)
class DownwardDerivationPacket:
    """Downward QSD -> Empirical Laboratory derivation packet (`prediction`, `conjecture`,
    or `generator`) enforcing derived `cell_accounting` and `operation_space_equivalence`."""

    derivation_kind: str
    operators: tuple[str, ...]
    depth_min: int = 0
    depth_max: int = 0
    requires_factor_completeness: bool = False
    operation_space_equivalence_required: bool = False
    claimed_cell_count: int | None = None


def validate_downward_derivation_packet(packet: DownwardDerivationPacket) -> tuple[bool, str]:
    """Validate downward membrane rules:
    - `derivation_kind` in `{'prediction', 'conjecture', 'generator'}`;
    - factor-completeness claims must require `operation_space_equivalence`;
    - `generator` packets must match `len(derive_grid(operators, depth_min, depth_max))`."""

    from .cells import derive_grid

    if packet.derivation_kind not in {"prediction", "conjecture", "generator"}:
        return False, f"Invalid derivation_kind {packet.derivation_kind!r}"
    if packet.requires_factor_completeness and not packet.operation_space_equivalence_required:
        return False, "Factor-completeness packet missing operation_space_equivalence precondition"
    derived_cells = derive_grid(
        packet.operators, depth_min=packet.depth_min, depth_max=packet.depth_max
    )
    if packet.derivation_kind == "generator":
        if len(derived_cells) == 0:
            return False, "Generator scope produces zero derived cells; register axis first"
        if packet.claimed_cell_count != len(derived_cells):
            return (
                False,
                f"Cell accounting mismatch: claimed {packet.claimed_cell_count}, derived {len(derived_cells)}",
            )
    return True, f"Valid {packet.derivation_kind} packet ({len(derived_cells)} derived cells)"
