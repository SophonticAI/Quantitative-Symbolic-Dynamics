# Transduction Equivalence, Differential Intake, & Developmental Pedagogy

*Machine-checked in [`lean/QSD/Weave.lean`](../lean/QSD/Weave.lean) (`classifyVariation_partition`, `inert_load_preserves_label_but_routes_to_thetaOpFactor`, `unkeyed_policy_conflict_impossible`, `keyed_policy_readout_consistent`) and [`lean/QSD/ExtensionCalculus.lean`](../lean/QSD/ExtensionCalculus.lean), and executable in [`qsd/transduction.py`](../qsd/transduction.py). Formalizes how typed `QSD` structures relate to external observations (`D ∘ N_θ`), how candidate phenomena are diagnosed differentially (`T → A → K → O → R → S`), and how operator trajectories are scheduled without output-policy collisions.*

---

## 1. Unified Generator Space & The Three-Way `D ∘ N_θ` Routing Theorem

`QSD` separates internal operational structure from surface realization through a unified parameter space $G(\theta_{\mathrm{op}}, \theta_{\mathrm{surface}})$, where $\theta_{\mathrm{op}}$ indexes operators, carriers, composition depth, and discernment-factor cells, while $\theta_{\mathrm{surface}}$ indexes structure-preserving expression dials $N_\theta$ paired with an inverse recognizer $D$.

### Why Label-Invariance Fails as a Boundary Criterion (Inert-Load Witness)

A naive taxonomy treats any transformation that preserves gold answers (`oracle(G') == oracle(G)`) as a surface variation. That criterion is mathematically unsound: adding closure-inert distractor premises $\Delta$ to a Horn theory preserves the queried label (`apply_policy(Cl(S ∪ Δ), q) == apply_policy(Cl(S), q)` by `cl_inert_context_invariance`), yet increases premise-selection load — an operational $\theta_{\mathrm{op}}$ factor, **not** a surface dial (`inert_load_preserves_label_but_routes_to_thetaOpFactor` in `Weave.lean` and `inert_load_routing_witness()` in `qsd/transduction.py`).

### The Three-Way Routing Partition (`classify_variation`)

The boundary between surface dials, operational factors, and new candidate operations is decided by **operational equivalence** ($G' \approx_{\mathrm{op}} G$: identical operator signature, derived closure/verdict, contrast movement, and factor coordinates):

| Condition under Reclaimed $G' = D(N_\theta(G))$ | Route (`VariationRoute`) | Mathematical Meaning |
| :--- | :--- | :--- |
| Vocabulary valid in `sorts.json`, law preserved, and $G' \approx_{\mathrm{op}} G$ | **`surface_dial`** | Pure expression variation holding the operational object fixed (e.g., necessity modal `"must"` rendering the same universal rule). |
| Vocabulary valid in `sorts.json` and law preserved, but $G' \not\approx_{\mathrm{op}} G$ | **`theta_op_factor`** | Operational variation within covered algebra (e.g., closure-inert distractor load or depth extension). |
| Vocabulary absent from `sorts.json` or governing operator law violated | **`candidate_operation`** | Genuine algebraic/kernel demand outside current operators (e.g., possibility modal `"may"` introducing $\Diamond Y \neq Y$). |

---

## 2. The Stratified 8-Class Residual Taxonomy & `T → A → K → O → R → S` Cascade

Asking *"Can the existing `QSD` kernels decompose an observed target stratum?"* is evaluated bottom-up across six ordered stages (`classify_intake_stratum` in `qsd/transduction.py`), assigning each stratum its **deepest** unmet requirement from the closed 8-class taxonomy `INTAKE_RESIDUAL_CLASSES`:

1. **`T` — Typing (`untyped_at_effort`):** Attempt structural typing under frozen recognizers and declared effort `EffortDeclaration(recognizer_versions, proposal_budget)`. Because parsing unauthored observations is semi-decidable (**proof-standard asymmetry**: coverage is positively provable; non-coverage is bounded-effort evidence), an untyped verdict without an explicit `EffortDeclaration` is rejected (`TransductionRoutingError`).
2. **`A` — Algebra (`algebra_gap`):** Check `operator`, `carrier`, and `factors` against `qsd/sorts.json`. Any missing sort routes to `candidate_operations` toward the two-witness `sort_extension` gate.
3. **`K` — Kernel (`kernel_gap`):** Query `qsd.registry.lookup(operator, carrier, facet, claim_bearing_only=True)`. Because `claim_bearing_only=True` excludes `baseline_only` rows such as `Cl / atom / NAF/naive`, a missing sound oracle surfaces immediately as a `kernel_gap`.
4. **`O` — Oracle Adjudication (`corpus_defect` vs. `proposed_corpus_defect`):** Compare the verified kernel oracle against target labels, **keyed on provenance**:
   - On a **provenance-known / authored** target, an oracle mismatch is decidably a `corpus_defect` (quarantined with an adjudication record);
   - On an **unauthored** target, a target defect and a systematic recognizer misparse are indistinguishable from inside (**the faithfulness limit**), routing to `proposed_corpus_defect` for blind external review rather than unilateral indictment.
5. **`R` — Generator Reach (`reach_gap`):** Verify whether the typed cell coordinates lie within registered $\theta_{\mathrm{op}}$ generator coverage.
6. **`S` — Surface Tolerance & Non-Circular Certification (`dial_gap` vs. `target_certified`):** Check per-feature surface residuals against tolerance; if all pass, validate `TargetCertificate` by **live re-executing** `execute_recipe()` (`verify_target_certificate` — a certificate that cites stored numbers without re-execution is invalid).

**Intake Completeness (`verify_intake_completeness`):** Third instance of `CompletenessRelativeToClass` — every stratum enumerated by frozen cartography carries either a verified `target_certified` record or a routed disposition (`missing == ()`).

---

## 3. Developmental `BUILD → EXPRESS` Schedule & Output-Policy Capacity Law

1. **Rounds Are Antichain Frontiers (`derive_operator_lattice`, `ExtensionCalculus.Frontier`):**
   Operators whose governing laws share no prerequisite edge (`match ∥ Cl¹ ∥ composition` at `L0`, `Cl* ∥ addr` at `L1`, `pol ∥ nf ∥ inv ∥ pi ∥ rho` at `L2`, and `cpl ∥ comm ∥ transduce ∥ flux ∥ quad ∥ saddle ∥ cgr` over their typed carriers) form verified semantic `Frontier` antichains (`verify_lattice_antichains()`). Co-emergent pairs (`neg ≍ Cl*`) interleave within a single round.
2. **Alternating `BUILD → EXPRESS` Phases (`evaluate_round_status`):**
   Every developmental round alternates **BUILD** (forcing cross-region operator geometry without requiring intermediate surface articulation) and **EXPRESS** (holding internal geometry stationary while calibrating an injective non-computing readout $\rho$). A round exits only at `expressed` — never at `unbuilt`, `computed_unexpressed`, or `readout_recomputes`.
3. **Output-Policy Conflict Capacity Law (`unkeyed_policy_conflict_impossible` in `Weave.lean`; `detect_policy_conflict` in `qsd/transduction.py`):**
   Distinct internal state-space operations compose across antichains, whereas **unkeyed conflicting output partitions** over an identical internal closure state collide deterministically: when an atom is unproven (`(posHit, negHit) = (false, false)`), `closed_binary` demands `'False'` while `open_ternary` demands `'Unknown'`. Conditioning readout on an explicit `PolicyMode` coordinate (`keyed_policy_readout_consistent`) eliminates the collision cleanly without corrupting shared internal closure geometry.

---

## 4. Carrier-Neutral Four-Way Return Coherence & Bidirectional Membrane

1. **Carrier-Neutral Four-Way Gate Decomposition (`ReturnCoherenceGate` in `Weave.lean` and `qsd/transduction.py`):**
   Transduction $N_\theta$ is carrier-neutral (applying across symbolic structures, executable code, continuous latent vectors, or bioelectric/physical boundary observables). Naive "round-trip" splits into four distinct properties:
   - **Return coherence across grades $k = 0, 1, 2$:** $D_k \circ N_k \simeq \mathrm{id}$ on objects ($k = 0$), contrast/morphism relations ($k = 1$), and commuting equations ($k = 2$).
   - **Claimed-factor realization under held complement (`factor_realized`):** Inverse view erasure alone satisfies $D \circ N = \mathrm{id}$ even on an identity/no-op forward map (`erasure_alone_insufficient_for_factor_realization` in `Weave.lean`); semantic certification requires exercising the claimed factor while holding the complement fixed, with contextual owner rejoin (`rejoinOwner?` / `rejoin_owner_complement`) failing closed if any port mutates.
   - **Measured reach (`measured_reach`):** $D_d(K_\eta(N_\theta(G))) \simeq G$ across the empirical perturbation kernel $K_\eta$.
   - **Carrier usability (`carrier_usable`):** Surface well-formedness, strictly separated from semantic certification.
2. **Bidirectional Derivation/Law Membrane (`DownwardDerivationPacket` & `validate_downward_derivation_packet`):**
   `QSD` is authoritative on *what follows algebraically*; an empirical laboratory is authoritative on *what holds in nature*. Downward packets (`prediction`, `conjecture`, `generator`) carry mechanically re-derived `cell_accounting` (`derive_grid`) and require `operation_space_equivalence` prior to any factor-completeness claim.
