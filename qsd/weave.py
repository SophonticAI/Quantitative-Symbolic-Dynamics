# Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
# Licensed under the BSD 3-Clause License with Explicit Patent Reservation (no patent license granted); see ../LICENSE.

"""The Weave Kernel — Compound Operational Surfaces (`W = (C, P)`).

Formalizes how heterogeneous QSD operator structures (`horn`, `relational`, `ordering`,
`grounded`) compose into multi-component graphs connected by typed ports across the
four-grade coupling ladder:

    mixture < parallel < dataflow < interlocked

Core guarantees:
1. **Monotone Weave Composition Theorem (Knaster–Tarski):** Every monotone component
   `F_i(S) = S | step_i(S & A_i)` over the union `Atom` carrier has a joint least fixed
   point `Cl_W` (`evaluate_fixed_point`, valid on cyclic monotone weaves as well) that is
   independent of component evaluation order.
2. **Acyclic Dataflow Corollary:** On acyclic port DAGs, single-pass topological evaluation
   (`evaluate_dataflow`) coincides with `evaluate_fixed_point` (`WeaveCycleError` on cycles).
3. **Cross-Kernel Stratification (`evaluate_stratified`):** Non-monotone components that
   consult absence/defeat (`horn` with `facet='NAF/stratified'` and `grounded` with explicit
   declarative `InstantiationRule` map `iota`) induce negative dependency edges; producers
   feeding negative edges sit in strictly lower strata, and cross-kernel negative cycles
   reject fail-loud (`WeaveNonStratifiableError`).
4. **Port Soundness Contracts (`P1`–`P4`):**
   - `P1`: carrier/adapter type soundness at validation (`WeaveValidationError`);
   - `P2`: registry-driven port-grain meta-set uniqueness for any component whose family
     carries `LawStatus('associativity', 'falsified')` (`WeavePortError`);
   - `P3`: fail-loud propagation of component kernel exceptions (`WeaveComponentError`);
   - `P4`: static vocabulary disjointness at validation + dynamic non-port closure inertness
     at evaluation (`WeavePortError`).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable

from . import epoch_i as _ep1
from . import pointer_action as _pa
from . import registry as _registry

Atom = _ep1.Atom
Rule = _ep1.Rule


class WeaveValidationError(ValueError):
    """Raised before evaluation when a weave violates schema, `P1`, `iota`, or `P4-static` contracts."""


class WeavePortError(ValueError):
    """Raised at evaluation when a port violates `P2` uniqueness or `P4-dynamic` closure inertness."""


class WeaveComponentError(ValueError):
    """Raised under `P3` when a component kernel raises a fail-loud inconsistency/non-stratifiability error."""


class WeaveCycleError(ValueError):
    """Raised when `evaluate_dataflow` (topological evaluation) is invoked on a cyclic port graph."""


class WeaveNonStratifiableError(ValueError):
    """Raised when an interlocked weave contains a cross-kernel negative cycle."""


@dataclass(frozen=True)
class Adapter:
    """Typed family embedding into the union `Atom` carrier."""

    family: str
    carrier_type: str


HORN_ADAPTER = Adapter(family="horn", carrier_type="atom")
RELATIONAL_ADAPTER = Adapter(family="relational", carrier_type="atom")
ORDERING_ADAPTER = Adapter(family="ordering", carrier_type="atom")
GROUNDED_ADAPTER = Adapter(family="grounded", carrier_type="atom")
POINTER_ACTION_ADAPTER = Adapter(family="pointer_action", carrier_type="atom")

ADAPTERS: dict[str, Adapter] = {
    "horn": HORN_ADAPTER,
    "relational": RELATIONAL_ADAPTER,
    "ordering": ORDERING_ADAPTER,
    "grounded": GROUNDED_ADAPTER,
    "pointer_action": POINTER_ACTION_ADAPTER,
}

FAMILIES = frozenset(ADAPTERS)
HORN_FACETS = frozenset({"monotone", "NAF/stratified"})
HORN_NAF_FACET = "NAF/stratified"
POINTER_WEAVE_MODES = frozenset({"transduce", "cpl", "flux", "saddle", "cgr"})


def _ordering_predicate(dimension: str) -> str:
    return f"gt_{dimension}"


def _ordering_pair_to_atom(pair: tuple[str, str], dimension: str) -> Atom:
    return Atom(_ordering_predicate(dimension), (str(pair[0]), str(pair[1])))


def _ordering_atom_to_pair(atom: Atom) -> tuple[str, str]:
    return (atom.args[0], atom.args[1])


def _relational_edge_to_atom(left: str, right: str, meta: str) -> Atom:
    return Atom(meta, (str(left), str(right)))


@dataclass(frozen=True)
class InstantiationRule:
    """Declarative `iota` rule mapping an incoming ground `Atom` to a closed-set `argument_id` and `attacks`."""

    atom: Atom
    argument_id: str
    attacks: tuple[str, ...] = ()


@dataclass(frozen=True)
class PointerTriggerRule:
    """Declarative cross-epoch `iota` rule mapping an incoming ground `Atom` to an embodied
    `pointer_action` contribution (`TransductionAction`, `(agent_idx, write_mask, prot_mask)`,
    `(src, dst, flow_q)`, or `gauge_matrix`)."""

    atom: Atom
    payload: Any


@dataclass(frozen=True)
class Component:
    """One typed operator component inside a `Weave`.

    Supported `family` values and `inputs` keys:
    - `'horn'`: `{'facts': [...], 'rules': [...], 'entities': [...], 'facet': 'monotone' | 'NAF/stratified'}`
    - `'relational'`: `{'edges': [(u, v), ...], 'edge_labels': [...], 'system': RelationalSystem (optional)}`
    - `'ordering'`: `{'pairs': [(a, b), ...], 'dimension': str}`
    - `'grounded'`: `{'arguments': [...], 'attacks': [(u, v), ...], 'iota': [InstantiationRule, ...], 'export': {arg_id: pred}}`
    """

    component_id: str
    family: str
    inputs: dict[str, Any] = field(default_factory=dict, hash=False)

    def __post_init__(self) -> None:
        if not isinstance(self.component_id, str) or not self.component_id:
            raise WeaveValidationError("component_id must be a non-empty string")


@dataclass(frozen=True)
class Port:
    """Directed typed port `source -> target` governed by `adapter_family`."""

    source: str
    target: str
    adapter_family: str


@dataclass(frozen=True)
class Weave:
    """Compound operational surface `W = (components, ports)`."""

    components: tuple[Component, ...]
    ports: tuple[Port, ...] = ()

    def component(self, component_id: str) -> Component:
        for c in self.components:
            if c.component_id == component_id:
                return c
        raise WeaveValidationError(f"No component {component_id!r} in weave")

    def component_ids(self) -> tuple[str, ...]:
        return tuple(c.component_id for c in self.components)


def _relational_system(component: Component) -> _ep1.RelationalSystem:
    return component.inputs.get("system", _ep1.CANONICAL_RELATIONAL_SYSTEM)


def _grounded_iota(component: Component) -> tuple[InstantiationRule, ...]:
    return tuple(component.inputs.get("iota", ()))


def _grounded_export_map(component: Component) -> dict[str, str]:
    return dict(component.inputs.get("export", {}))


def _grounded_base_arguments(component: Component) -> set[str]:
    return set(component.inputs.get("arguments", ()))


def _grounded_base_attacks(component: Component) -> list[tuple[str, str]]:
    return [(str(u), str(v)) for u, v in component.inputs.get("attacks", ())]


def _horn_facet(component: Component) -> str:
    return str(component.inputs.get("facet", "monotone"))


def _incoming_ports(weave: Weave, target_id: str) -> list[Port]:
    return [p for p in weave.ports if p.target == target_id and p.source != p.target]


def _component_input_atoms(component: Component) -> set[Atom]:
    fam = component.family
    if fam == "horn":
        return set(component.inputs.get("facts", ()))
    if fam == "relational":
        sys_obj = _relational_system(component)
        atoms: set[Atom] = set()
        edges = component.inputs.get("edges", ())
        labels = component.inputs.get("edge_labels", ())
        for (left, right), label in zip(edges, labels):
            meta = sys_obj.surface_to_meta.get(_ep1.normalize_relation_label(label))
            if meta is not None:
                atoms.add(_relational_edge_to_atom(str(left), str(right), meta))
        return atoms
    if fam == "ordering":
        dim = str(component.inputs["dimension"])
        return {_ordering_pair_to_atom(pair, dim) for pair in component.inputs.get("pairs", ())}
    if fam == "grounded":
        return set()
    if fam == "pointer_action":
        return set()
    raise WeaveValidationError(f"Unknown weave family {fam!r}; expected one of {sorted(FAMILIES)}")


def _component_vocabulary(component: Component) -> set[str]:
    fam = component.family
    if fam == "horn":
        vocab: set[str] = {a.predicate for a in component.inputs.get("facts", ())}
        for rule in component.inputs.get("rules", ()):
            for atom in (*rule.premises, rule.conclusion):
                vocab.add(atom.predicate)
        return vocab
    if fam == "relational":
        return set(_relational_system(component).meta_to_surface.keys())
    if fam == "ordering":
        return {_ordering_predicate(str(component.inputs["dimension"]))}
    if fam == "grounded":
        return set(_grounded_export_map(component).values())
    if fam == "pointer_action":
        exp = str(component.inputs.get("export_predicate", "")).strip()
        return {exp} if exp else set()
    raise WeaveValidationError(f"Unknown weave family {fam!r}")


def _families_with_falsified_associativity() -> frozenset[str]:
    """Derive `P2`-gated weave families directly from `qsd.registry.REGISTRY`."""

    out: set[str] = set()
    for entry in _registry.REGISTRY:
        for law in entry.laws:
            if law.law_form == "associativity" and law.support == "falsified":
                prefix = entry.facet.split("/")[0]
                out.add(prefix)
    return frozenset(out)


def _relational_export_with_p2(source: Component, source_closure: set[Atom]) -> set[Atom]:
    sys_obj = _relational_system(source)
    metas_by_edge: dict[tuple[str, str], set[str]] = {}
    for atom in source_closure:
        if atom.predicate in sys_obj.meta_to_surface and len(atom.args) == 2:
            metas_by_edge.setdefault((atom.args[0], atom.args[1]), set()).add(atom.predicate)

    export: set[Atom] = set()
    for edge, metas in metas_by_edge.items():
        if len(metas) != 1:
            raise WeavePortError(
                f"P2 violation: relational component {source.component_id!r} derives non-unique "
                f"meta-set for edge {edge} at port grain: {sorted(metas)}"
            )
        (meta,) = tuple(metas)
        export.add(Atom(meta, edge))
    return export


_P2_GATES: dict[str, Callable[[Component, set[Atom]], set[Atom]]] = {
    "relational": _relational_export_with_p2,
}


def _export_atoms(source: Component, source_closure: set[Atom]) -> set[Atom]:
    p2_families = _families_with_falsified_associativity()
    if source.family in p2_families:
        gate = _P2_GATES.get(source.family)
        if gate is None:
            raise WeavePortError(
                f"P2: family {source.family!r} carries associativity:falsified in REGISTRY "
                "but has no registered port-grain uniqueness gate"
            )
        return gate(source, source_closure)
    if source.family == "ordering":
        pred = _ordering_predicate(str(source.inputs["dimension"]))
        return {a for a in source_closure if a.predicate == pred}
    if source.family == "grounded":
        export_preds = set(_grounded_export_map(source).values())
        return {a for a in source_closure if a.predicate in export_preds}
    if source.family == "pointer_action":
        exp = str(source.inputs["export_predicate"])
        return {a for a in source_closure if a.predicate == exp}
    if source.family == "horn":
        return set(source_closure)
    raise WeaveValidationError(f"Unknown weave family {source.family!r}")


def _validate_horn_component(component: Component) -> None:
    facet = _horn_facet(component)
    if facet not in HORN_FACETS:
        raise WeaveValidationError(
            f"Horn component {component.component_id!r} declares unsupported facet {facet!r}; "
            f"legal weave facets are {sorted(HORN_FACETS)} ('NAF/naive' is claim-barred)"
        )
    for rule in component.inputs.get("rules", ()):
        free = sorted({v for atom in (*rule.premises, rule.conclusion) for v in atom.free_vars()})
        if len(free) > 1:
            raise WeaveValidationError(
                f"Horn component {component.component_id!r} carries rule with >1 free variable {free!r}"
            )


def _validate_grounded_component(weave: Weave, component: Component) -> None:
    closed = _grounded_base_arguments(component)
    if not closed:
        raise WeaveValidationError(
            f"Grounded component {component.component_id!r} must declare a non-empty closed argument set"
        )
    iota = _grounded_iota(component)
    has_inflow = bool(_incoming_ports(weave, component.component_id))
    if has_inflow and not iota:
        raise WeaveValidationError(
            f"Grounded component {component.component_id!r} has port inflow but declares no iota map"
        )
    for rule in iota:
        if not isinstance(rule, InstantiationRule):
            raise WeaveValidationError(
                f"Grounded component {component.component_id!r}: iota entries must be InstantiationRule"
            )
        if rule.argument_id not in closed:
            raise WeaveValidationError(
                f"Grounded component {component.component_id!r}: iota argument_id {rule.argument_id!r} "
                f"outside closed set {sorted(closed)}"
            )
        for tgt in rule.attacks:
            if tgt not in closed:
                raise WeaveValidationError(
                    f"Grounded component {component.component_id!r}: iota attack target {tgt!r} "
                    f"outside closed set {sorted(closed)}"
                )
    for arg_id in _grounded_export_map(component):
        if arg_id not in closed:
            raise WeaveValidationError(
                f"Grounded component {component.component_id!r}: export argument_id {arg_id!r} "
                f"outside closed set {sorted(closed)}"
            )
    for src, tgt in _grounded_base_attacks(component):
        if src not in closed or tgt not in closed:
            raise WeaveValidationError(
                f"Grounded component {component.component_id!r}: base attack ({src!r}, {tgt!r}) "
                f"outside closed set {sorted(closed)}"
            )


def _validate_pointer_action_component(weave: Weave, component: Component) -> None:
    mode = str(component.inputs.get("mode", ""))
    if mode not in POINTER_WEAVE_MODES:
        raise WeaveValidationError(
            f"pointer_action component {component.component_id!r} requires mode in {sorted(POINTER_WEAVE_MODES)}, got {mode!r}"
        )
    exp = str(component.inputs.get("export_predicate", "")).strip()
    if not exp:
        raise WeaveValidationError(
            f"pointer_action component {component.component_id!r} must declare non-empty 'export_predicate'"
        )
    iota = tuple(component.inputs.get("iota", ()))
    if _incoming_ports(weave, component.component_id) and not iota:
        raise WeaveValidationError(
            f"pointer_action component {component.component_id!r} has port inflow but declares no 'iota' rules"
        )
    for rule in iota:
        if not isinstance(rule, PointerTriggerRule):
            raise WeaveValidationError(
                f"pointer_action component {component.component_id!r}: iota entries must be PointerTriggerRule"
            )


def validate_weave(weave: Weave) -> None:
    """Validate `weave` prior to evaluation (`P1`, `iota`, `NAF/naive` ban, `P2` gate presence, `P4-static`)."""

    ids = weave.component_ids()
    if len(set(ids)) != len(ids):
        raise WeaveValidationError(f"Duplicate component_id in weave: {ids}")

    for comp in weave.components:
        if comp.family not in FAMILIES:
            raise WeaveValidationError(f"Unknown weave family {comp.family!r}; expected {sorted(FAMILIES)}")
        if comp.family == "horn":
            _validate_horn_component(comp)
        elif comp.family == "grounded":
            _validate_grounded_component(weave, comp)
        elif comp.family == "pointer_action":
            _validate_pointer_action_component(weave, comp)
        elif comp.family == "ordering" and "dimension" not in comp.inputs:
            raise WeaveValidationError(f"Ordering component {comp.component_id!r} requires 'dimension'")

    id_set = set(ids)
    for port in weave.ports:
        if port.source not in id_set:
            raise WeaveValidationError(f"Port {port.source!r}->{port.target!r} names missing source")
        if port.target not in id_set:
            raise WeaveValidationError(f"Port {port.source!r}->{port.target!r} names missing target")
        if port.adapter_family not in ADAPTERS:
            raise WeaveValidationError(f"Port declares unknown adapter_family {port.adapter_family!r}")
        source_comp = weave.component(port.source)
        if port.adapter_family != source_comp.family:
            raise WeaveValidationError(
                f"P1 type mismatch on port {port.source!r}->{port.target!r}: declared adapter "
                f"{port.adapter_family!r} != source family {source_comp.family!r}"
            )

    p2_families = _families_with_falsified_associativity()
    sources_with_ports = {p.source for p in weave.ports if p.source != p.target}
    for comp in weave.components:
        if comp.component_id in sources_with_ports and comp.family in p2_families and comp.family not in _P2_GATES:
            raise WeaveValidationError(
                f"Component {comp.component_id!r} ({comp.family}) carries associativity:falsified "
                "but has no registered P2 port-grain gate"
            )

    # P4-static vocabulary disjointness across unported component pairs
    vocab = {c.component_id: _component_vocabulary(c) for c in weave.components}
    ported_pairs = {frozenset({p.source, p.target}) for p in weave.ports}
    comps = weave.components
    for i in range(len(comps)):
        for j in range(i + 1, len(comps)):
            a, b = comps[i].component_id, comps[j].component_id
            overlap = vocab[a] & vocab[b]
            if overlap and frozenset({a, b}) not in ported_pairs:
                pred = sorted(overlap)[0]
                raise WeaveValidationError(
                    f"P4-static vocabulary collision: components {a!r} and {b!r} both author "
                    f"predicate {pred!r} without a declared port"
                )


def _run_grounded(component: Component, view: set[Atom]) -> set[Atom]:
    arguments = _grounded_base_arguments(component)
    attacks = list(_grounded_base_attacks(component))
    for rule in _grounded_iota(component):
        if rule.atom in view:
            arguments.add(rule.argument_id)
            for tgt in rule.attacks:
                attacks.append((rule.argument_id, tgt))
    labelling = _ep1.grounded_labelling(arguments, attacks)
    out = set(view)
    for arg_id, pred in _grounded_export_map(component).items():
        if labelling.get(arg_id) == _ep1.IN_LABEL:
            out.add(Atom(pred, (arg_id,)))
    return out


def _run_pointer_action(component: Component, view: set[Atom]) -> set[Atom]:
    mode = str(component.inputs["mode"])
    exp = str(component.inputs["export_predicate"])
    iota: tuple[PointerTriggerRule, ...] = tuple(component.inputs.get("iota", ()))
    out = {a for a in view if a.predicate != exp}

    if mode == "transduce":
        state = set(component.inputs.get("state", ()))
        resources = tuple(component.inputs.get("resources", (0,)))
        plan = list(component.inputs.get("actions", ()))
        for tr in iota:
            if tr.atom in view:
                plan.append(tr.payload)
        try:
            _pa.run_plan(state, resources, tuple(plan))
            out.add(Atom(exp, ("solvent",)))
        except _pa.TransductionError:
            out.add(Atom(exp, ("breach",)))
        return out

    if mode == "saddle":
        masks = tuple(component.inputs["masks"])
        ubits = int(component.inputs["universe_bits"])
        writes = list(component.inputs.get("writes", (0,) * len(masks)))
        prot = list(component.inputs.get("protected", (0,) * len(masks)))
        for tr in iota:
            if tr.atom in view:
                idx, w_mask, p_mask = tr.payload
                writes[idx] |= int(w_mask)
                prot[idx] |= int(p_mask)
        verdict = _pa.guarded_or_rescue(tuple(masks), tuple(writes), tuple(prot), universe_bits=ubits)
        out.add(Atom(exp, ("rescued" if verdict.rescued else "blocked",)))
        return out

    if mode == "flux":
        verts = tuple(component.inputs["vertices"])
        progress = component.inputs.get("progress", 0)
        flows: dict[tuple[str, str], Any] = dict(component.inputs.get("flows", {}))
        for tr in iota:
            if tr.atom in view:
                u, v, amt = tr.payload
                flows[(str(u), str(v))] = _pa.q(flows.get((str(u), str(v)), 0)) + _pa.q(amt)
        verdict_f = _pa.decompose_path_current(verts, flows, progress=progress)
        out.add(Atom(exp, (verdict_f.regime,)))
        return out

    if mode == "cpl":
        r_vec = component.inputs["reader"]
        a_vec = component.inputs["writer"]
        g_mat = component.inputs.get("gauge_matrix", ((1, 0), (0, 1)))
        for tr in iota:
            if tr.atom in view:
                g_mat = tr.payload
        twin = _pa.gauge_twin_chimera(r_vec, a_vec, g_mat)
        out.add(Atom(exp, ("chimera_moves" if twin.chimera_moves else "chimera_holds",)))
        return out

    if mode == "cgr":
        pi_m = component.inputs["pi"]
        lam_m = component.inputs["lam"]
        phi_m = component.inputs["phi"]
        macro_m = component.inputs["phi_macro"]
        for tr in iota:
            if tr.atom in view:
                phi_m = tr.payload
        split = _pa.defect_decomposition(pi_m, lam_m, phi_m, macro_m)
        out.add(Atom(exp, ("lumpable" if split.lumpable else "dispersive",)))
        return out

    raise WeaveValidationError(f"Unsupported pointer_action mode {mode!r}")


def _run_monotone_component_closure(component: Component, view: set[Atom]) -> set[Atom]:
    fam = component.family
    try:
        if fam == "horn":
            if _horn_facet(component) == HORN_NAF_FACET:
                raise WeaveValidationError(
                    f"Component {component.component_id!r} uses 'NAF/stratified'; "
                    "use evaluate_stratified or weave_closure"
                )
            rules = list(component.inputs.get("rules", ()))
            return set(_ep1.closure(view, rules))
        if fam == "relational":
            sys_obj = _relational_system(component)
            edges: list[tuple[str, str]] = []
            labels: list[str] = []
            for atom in view:
                if atom.predicate in sys_obj.meta_to_surface and len(atom.args) == 2:
                    edges.append((atom.args[0], atom.args[1]))
                    labels.append(atom.predicate)
            graph = _ep1.close_relation_graph(edges, labels, sys_obj)
            out = set(view)
            for (left, right), metas in graph.items():
                for meta in metas:
                    out.add(Atom(meta, (left, right)))
            return out
        if fam == "ordering":
            dim = str(component.inputs["dimension"])
            pred = _ordering_predicate(dim)
            pairs = {
                _ordering_atom_to_pair(a)
                for a in view
                if a.predicate == pred and len(a.args) == 2
            }
            closed_pairs = _ep1.transitive_order_closure(pairs)
            out = {a for a in view if a.predicate != pred}
            out |= {_ordering_pair_to_atom(p, dim) for p in closed_pairs}
            return out
    except (
        _ep1.InconsistentOrderError,
        _ep1.MultiFreeVariableError,
        _ep1.EpochIKernelError,
    ) as exc:
        raise WeaveComponentError(
            f"Component {component.component_id!r} ({fam}) rejected: {type(exc).__name__}: {exc}"
        ) from exc
    raise WeaveValidationError(
        f"Monotone weave evaluator requires horn/relational/ordering component; got {fam!r}"
    )


def _run_epoch_i_component_closure(component: Component, view: set[Atom]) -> set[Atom]:
    fam = component.family
    if fam in {"relational", "ordering"} or (fam == "horn" and _horn_facet(component) != HORN_NAF_FACET):
        return _run_monotone_component_closure(component, view)
    try:
        if fam == "horn":
            rules = list(component.inputs.get("rules", ()))
            entities = set(component.inputs.get("entities", ())) | set(_ep1.collect_entities(view))
            closed = _ep1.closure_stratified(view, rules, entities)
            _ep1._assert_globally_consistent(closed)
            return set(closed)
        if fam == "grounded":
            return _run_grounded(component, view)
    except (
        _ep1.NonStratifiableError,
        _ep1.ContradictionError,
        _ep1.MultiFreeVariableError,
        _ep1.EpochIKernelError,
    ) as exc:
        raise WeaveComponentError(
            f"Component {component.component_id!r} ({fam}) rejected: {type(exc).__name__}: {exc}"
        ) from exc
    raise WeaveValidationError(
        f"Epoch-I stratified weave evaluator does not execute {fam!r}; use weave_closure"
    )


def _run_component_closure(component: Component, view: set[Atom]) -> set[Atom]:
    if component.family == "pointer_action":
        try:
            return _run_pointer_action(component, view)
        except (_pa.PointerActionKernelError, _pa.SingularMatrixError) as exc:
            raise WeaveComponentError(
                f"Component {component.component_id!r} (pointer_action) rejected: {type(exc).__name__}: {exc}"
            ) from exc
    return _run_epoch_i_component_closure(component, view)


def _topological_order(weave: Weave) -> list[str]:
    ids = list(weave.component_ids())
    indeg = {i: 0 for i in ids}
    succ: dict[str, list[str]] = {i: [] for i in ids}
    for p in weave.ports:
        if p.source != p.target:
            succ[p.source].append(p.target)
            indeg[p.target] += 1
    ready = [i for i in ids if indeg[i] == 0]
    order: list[str] = []
    while ready:
        node = ready.pop(0)
        order.append(node)
        for nxt in succ[node]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.append(nxt)
        ready.sort(key=ids.index)
    if len(order) != len(ids):
        cyclic = sorted(i for i in ids if i not in set(order))
        raise WeaveCycleError(
            f"Port graph contains a cycle through {cyclic}; use evaluate_fixed_point "
            "for cyclic monotone weaves or evaluate_stratified for interlocked weaves"
        )
    return order


def _audit_p4_with_runner(
    weave: Weave,
    views: dict[str, set[Atom]],
    runner: Callable[[Component, set[Atom]], set[Atom]],
) -> None:
    for comp in weave.components:
        cid = comp.component_id
        own_vocab = _component_vocabulary(comp)
        declared_view = _component_input_atoms(comp)
        for port in _incoming_ports(weave, cid):
            src_comp = weave.component(port.source)
            declared_view |= _export_atoms(src_comp, views[port.source])
        declared_closure = runner(comp, declared_view)
        actual_own = {a for a in views[cid] if a.predicate in own_vocab}
        declared_own = {a for a in declared_closure if a.predicate in own_vocab}
        if actual_own != declared_own:
            diff = sorted((a.predicate, a.args) for a in (actual_own ^ declared_own))[:5]
            raise WeavePortError(
                f"P4-dynamic violation at component {cid!r}: undeclared cross-component flow {diff}"
            )


def audit_p4(weave: Weave, views: dict[str, set[Atom]]) -> None:
    """`P4-dynamic`: verify that non-port atoms never alter any component's own-vocabulary closure."""

    _audit_p4_with_runner(weave, views, _run_component_closure)


def evaluate_fixed_point(weave: Weave, *, strict: bool = True) -> dict[str, set[Atom]]:
    """Monotone joint least fixed point over `weave` (accepts cyclic monotone port graphs)."""

    validate_weave(weave)
    views = {c.component_id: _component_input_atoms(c) for c in weave.components}
    changed = True
    while changed:
        changed = False
        for comp in weave.components:
            closed = _run_monotone_component_closure(comp, views[comp.component_id])
            if closed != views[comp.component_id]:
                views[comp.component_id] = closed
                changed = True
        for port in weave.ports:
            if port.source == port.target:
                continue
            exported = _export_atoms(weave.component(port.source), views[port.source])
            merged = views[port.target] | exported
            if merged != views[port.target]:
                views[port.target] = merged
                changed = True
    if strict:
        _audit_p4_with_runner(weave, views, _run_monotone_component_closure)
    return views


def evaluate_dataflow(weave: Weave, *, strict: bool = True) -> dict[str, set[Atom]]:
    """Single-pass topological evaluation over acyclic port DAGs (`WeaveCycleError` on cycles)."""

    validate_weave(weave)
    order = _topological_order(weave)
    views = {c.component_id: _component_input_atoms(c) for c in weave.components}
    for cid in order:
        comp = weave.component(cid)
        for port in _incoming_ports(weave, cid):
            views[cid] |= _export_atoms(weave.component(port.source), views[port.source])
        views[cid] = _run_monotone_component_closure(comp, views[cid])
    if strict:
        _audit_p4_with_runner(weave, views, _run_monotone_component_closure)
    return views


def _is_negative_consumer(component: Component) -> bool:
    if component.family in {"grounded", "pointer_action"}:
        return True
    if component.family == "horn" and _horn_facet(component) == HORN_NAF_FACET:
        return True
    return False


def _negative_edge_consumer(component: Component) -> bool:
    if component.family in {"grounded", "pointer_action"}:
        return True
    if component.family == "horn" and _horn_facet(component) == HORN_NAF_FACET:
        return any(any(p.negated for p in r.premises) for r in component.inputs.get("rules", ()))
    return False


def weave_strata(weave: Weave) -> list[list[str]]:
    """Partition `weave` components into bottom-up cross-kernel strata (`WeaveNonStratifiableError` on negative cycles)."""

    ids = list(weave.component_ids())
    stratum = {i: 0 for i in ids}
    bound = len(ids)
    neg_consumer = {c.component_id: _negative_edge_consumer(c) for c in weave.components}
    edges = [(p.source, p.target) for p in weave.ports if p.source != p.target]

    changed = True
    while changed:
        changed = False
        for src, tgt in edges:
            req = stratum[src] + 1 if neg_consumer[tgt] else stratum[src]
            if stratum[tgt] < req:
                stratum[tgt] = req
                changed = True
                if stratum[tgt] > bound:
                    cycle = sorted(i for i in ids if stratum[i] > 0 and neg_consumer.get(i)) or sorted({src, tgt})
                    raise WeaveNonStratifiableError(
                        f"Cross-kernel negative cycle detected across components {cycle}"
                    )
    buckets: dict[int, list[str]] = {}
    for cid in ids:
        buckets.setdefault(stratum[cid], []).append(cid)
    return [sorted(buckets[level]) for level in sorted(buckets)]


def _evaluate_stratified_with_runner(
    weave: Weave,
    runner: Callable[[Component, set[Atom]], set[Atom]],
    *,
    strict: bool = True,
) -> dict[str, set[Atom]]:
    validate_weave(weave)
    strata = weave_strata(weave)
    views = {c.component_id: _component_input_atoms(c) for c in weave.components}
    settled: set[str] = set()

    for stratum in strata:
        stratum_set = set(stratum)
        for cid in stratum:
            for port in _incoming_ports(weave, cid):
                if port.source in settled:
                    views[cid] = views[cid] | _export_atoms(weave.component(port.source), views[port.source])
        internal_ports = tuple(
            p for p in weave.ports if p.source in stratum_set and p.target in stratum_set
        )
        changed = True
        while changed:
            changed = False
            for cid in stratum:
                closed = runner(weave.component(cid), views[cid])
                if closed != views[cid]:
                    views[cid] = closed
                    changed = True
            for port in internal_ports:
                if port.source == port.target:
                    continue
                exported = _export_atoms(weave.component(port.source), views[port.source])
                merged = views[port.target] | exported
                if merged != views[port.target]:
                    views[port.target] = merged
                    changed = True
        settled |= stratum_set

    if strict:
        _audit_p4_with_runner(weave, views, runner)
    return views


def evaluate_stratified(weave: Weave, *, strict: bool = True) -> dict[str, set[Atom]]:
    """Interlocked-grade cross-kernel stratified evaluation (`horn` `NAF/stratified` + `grounded` `iota`)."""

    return _evaluate_stratified_with_runner(weave, _run_epoch_i_component_closure, strict=strict)


def weave_closure(weave: Weave, *, strict: bool = True) -> dict[str, set[Atom]]:
    """Registry oracle (`Cl` on compound weaves): dispatches monotone weaves to `evaluate_fixed_point`,
    Epoch-I interlocked weaves to `evaluate_stratified`, and heterogeneous cross-epoch weaves
    containing `pointer_action` components across Epoch-I and Epoch-II ports."""

    validate_weave(weave)
    if any(c.family == "pointer_action" for c in weave.components):
        return _evaluate_stratified_with_runner(weave, _run_component_closure, strict=strict)
    if any(_is_negative_consumer(c) for c in weave.components):
        return evaluate_stratified(weave, strict=strict)
    return evaluate_fixed_point(weave, strict=strict)
