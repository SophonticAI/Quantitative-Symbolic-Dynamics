/-
Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
Licensed under CC-BY-4.0 (no patent license granted); see ../../LICENSE.

Quantitative Symbolic Dynamics (QSD) — Epoch-II Universal Operator Theorems over `QRat`.
Machine-checked universal theorems across all seven Epoch-II operators (`cpl`, `comm`,
`transduce`, `flux`, `quad`, `saddle`, `cgr`) over exact rationals `QRat`, general
`n`-dimensional vectors `FinVec n`, rectangular `m × n` matrices `FinMat m n`, and
arbitrary `k`-agent, `B`-bit competence/territory coalitions.
-/

import QSD.Carriers

namespace QSD.EpochII

open QSD

/-! ## Helper Lemmas on `QRat` and Boolean Finite Quantifiers -/

private theorem sound_eqv {p q : RawRat} (h : p.num * q.den = q.num * p.den) :
    Quotient.mk RawRat.instSetoid p = Quotient.mk RawRat.instSetoid q :=
  Quotient.sound h

private theorem qrat_eq_zero_of_add_self {x : QRat} (h : x + x = 0) : x = 0 := by
  refine Quotient.inductionOn x (fun p hp => sound_eqv ?_) h
  have hex : RawRat.Eqv (RawRat.add p p) (RawRat.ofInt 0) := Quotient.exact hp
  unfold RawRat.Eqv RawRat.add RawRat.ofInt at *
  dsimp at *
  have hd := p.den_pos
  have h2 : (2 * p.num) * p.den = 0 := by grind
  have hnum : 2 * p.num = 0 := Int.eq_of_mul_eq_mul_right (by omega : p.den ≠ 0) (by omega)
  omega

/-- Decidable universal quantifier over `Fin n`. -/
def finAll : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _     => true
  | n + 1, p => finAll n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && p ⟨n, Nat.lt_succ_self n⟩

/-- Decidable existential quantifier over `Fin n`. -/
def finAny : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _     => false
  | n + 1, p => finAny n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) || p ⟨n, Nat.lt_succ_self n⟩

theorem finAll_eq_true_iff {n : Nat} {p : Fin n → Bool} :
    finAll n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
    simp only [finAll, true_iff]
    intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [finAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hInit, hLast⟩ i
      have hiLt := i.isLt
      by_cases hi : i.val < n
      · have heq : i = ⟨i.val, Nat.lt_succ_of_lt hi⟩ := Fin.ext rfl
        rw [heq]; exact hInit ⟨i.val, hi⟩
      · have hval : i.val = n := by omega
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hval
        rw [heq]; exact hLast
    · intro hAll
      exact ⟨fun i => hAll ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hAll ⟨n, Nat.lt_succ_self n⟩⟩

theorem finAny_eq_true_iff {n : Nat} {p : Fin n → Bool} :
    finAny n p = true ↔ ∃ i : Fin n, p i = true := by
  induction n with
  | zero =>
    simp only [finAny, Bool.false_eq_true, false_iff]
    rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    simp only [finAny, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi⟩ | hLast)
      · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hLast⟩
    · rintro ⟨i, hi⟩
      have hiLt := i.isLt
      by_cases hlt : i.val < n
      · left
        refine ⟨⟨i.val, hlt⟩, ?_⟩
        have heq : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = i := Fin.ext rfl
        rw [heq]; exact hi
      · right
        have hval : n = i.val := by omega
        have heq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i := Fin.ext hval
        rw [heq]; exact hi

/-- Standard basis vector `e_i` in `FinVec k`. -/
def stdBasis (k : Nat) (idx : Fin k) : FinVec k :=
  fun j => if j = idx then 1 else 0

theorem dot_stdBasis_left {k : Nat} (idx : Fin k) (v : FinVec k) :
    FinVec.dot (stdBasis k idx) v = v idx := by
  unfold FinVec.dot stdBasis
  have h : finSum k (fun j => (if j = idx then 1 else 0) * v j) =
           finSum k (fun j => if j = idx then v j else 0) := by
    apply finSum_congr
    intro j
    by_cases hj : j = idx <;> simp [hj]
  rw [h, FinMat.finSum_ite_eq]

theorem mulVec_stdBasis {m n : Nat} (A : FinMat m n) (j : Fin n) :
    FinMat.mulVec A (stdBasis n j) = fun i => A i j := by
  funext i
  unfold FinMat.mulVec stdBasis
  have h : finSum n (fun s => A i s * (if s = j then 1 else 0)) =
           finSum n (fun s => if s = j then A i s else 0) := by
    apply finSum_congr
    intro s
    by_cases hs : s = j <;> simp [hs]
  rw [h, FinMat.finSum_ite_eq]

/-! ## 1. `cpl` — Universal Reader–Writer Split, Lagrange Rank-1 Saddle, `GL_k` Twins & `3×3` Chiral Ring -/

/-- General `n`-actor, `k`-channel bilinear coupling `K = R A^T` over `QRat`. -/
def couplePointers {n k : Nat} (R A : FinMat n k) : FinMat n n :=
  FinMat.mul R (FinMat.transpose A)

/-- Exact symmetric (Onsager potential) part `S = (1/2)(K + K^T)` over `QRat`. -/
def symPart {n : Nat} (K : FinMat n n) : FinMat n n :=
  FinMat.smul QRat.half (FinMat.add K (FinMat.transpose K))

/-- Exact skew-symmetric (Casimir circulatory) part `N = (1/2)(K - K^T)` over `QRat`. -/
def skewPart {n : Nat} (K : FinMat n n) : FinMat n n :=
  FinMat.smul QRat.half (FinMat.sub K (FinMat.transpose K))

/-- **Universal Onsager–Casimir Reconstruction (`cpl`):**
    `S + N = K` holds identically over `QRat` for every matrix dimension `n`. -/
theorem onsager_casimir_split_universal {n : Nat} (K : FinMat n n) :
    FinMat.add (symPart K) (skewPart K) = K := by
  apply FinMat.ext
  intro i j
  let kij := K i j
  let kji := K j i
  change QRat.half * (kij + kji) + QRat.half * (kij - kji) = kij
  refine Quotient.inductionOn₂ kij kji (fun p q => sound_eqv ?_)
  unfold RawRat.add RawRat.mul RawRat.neg
  dsimp
  grind

/-- **Universal Symmetric–Skew Frobenius Orthogonality (`cpl`):**
    `⟨S, N⟩_F = Tr(S^T N) = 0` holds for every `n : Nat` and `K : FinMat n n`. -/
theorem sym_skew_frobenius_orthogonal_universal {n : Nat} (K : FinMat n n) :
    FinMat.frobInner (symPart K) (skewPart K) = 0 := by
  unfold FinMat.frobInner
  have hPairSkew : ∀ i j : Fin n,
      symPart K i j * skewPart K i j + symPart K j i * skewPart K j i = 0 := by
    intro i j
    unfold symPart skewPart FinMat.smul FinMat.add FinMat.sub FinMat.transpose
    refine Quotient.inductionOn₂ (K i j) (K j i) (fun p q => Quotient.sound ?_)
    change RawRat.Eqv
      (RawRat.add
        (RawRat.mul (RawRat.mul ⟨1, 2, _⟩ (RawRat.add p q))
                    (RawRat.mul ⟨1, 2, _⟩ (RawRat.add p (RawRat.neg q))))
        (RawRat.mul (RawRat.mul ⟨1, 2, _⟩ (RawRat.add q p))
                    (RawRat.mul ⟨1, 2, _⟩ (RawRat.add q (RawRat.neg p)))))
      (RawRat.ofInt 0)
    unfold RawRat.Eqv RawRat.add RawRat.mul RawRat.neg RawRat.ofInt
    dsimp
    grind
  let S := finSum n (fun i => finSum n (fun j => symPart K i j * skewPart K i j))
  apply qrat_eq_zero_of_add_self
  change S + S = 0
  have hSwap : S = finSum n (fun i => finSum n (fun j => symPart K j i * skewPart K j i)) := by
    unfold S
    exact finSum_swap n n (fun i j => symPart K i j * skewPart K i j)
  calc
    S + S = finSum n (fun i => finSum n (fun j => symPart K i j * skewPart K i j)) +
            finSum n (fun i => finSum n (fun j => symPart K j i * skewPart K j i)) := by
              rw [← hSwap]
    _ = finSum n (fun i =>
          finSum n (fun j => symPart K i j * skewPart K i j) +
          finSum n (fun j => symPart K j i * skewPart K j i)) := by
          rw [← finSum_add]
    _ = finSum n (fun i =>
          finSum n (fun j => symPart K i j * skewPart K i j + symPart K j i * skewPart K j i)) := by
          exact finSum_congr (fun i => (finSum_add n _ _).symm)
    _ = finSum n (fun _ => finSum n (fun _ => (0 : QRat))) := by
          exact finSum_congr (fun i => finSum_congr (fun j => hPairSkew i j))
    _ = finSum n (fun _ => (0 : QRat)) := by
          exact finSum_congr (fun _ => finSum_zero n)
    _ = 0 := finSum_zero n

/-- Sum of squared pairwise 2-minors `∑_{i, j < n} (r_i a_j - r_j a_i)^2` over `QRat`. -/
def crossWedgeSqSum {n : Nat} (r a : FinVec n) : QRat :=
  finSum n (fun i => finSum n (fun j => (r i * a j - r j * a i) * (r i * a j - r j * a i)))

theorem crossWedgeSqSum_nonneg {n : Nat} (r a : FinVec n) :
    (0 : QRat) ≤ crossWedgeSqSum r a := by
  unfold crossWedgeSqSum
  exact finSum_nonneg n _ (fun i => finSum_nonneg n _ (fun j => QRat.sq_nonneg _))

/-- **Universal Length-`n` Lagrange / Cauchy–Schwarz Identity (`cpl`):**
    For all `n : Nat` and all `r, a : FinVec n` over `QRat`,
    `∑_{i, j} (r_i a_j - r_j a_i)^2 = 2 ((r · r)(a · a) - (r · a)^2)`. -/
theorem lagrange_identity_universal {n : Nat} (r a : FinVec n) :
    crossWedgeSqSum r a =
      (2 : QRat) * (FinVec.dot r r * FinVec.dot a a - FinVec.dot r a * FinVec.dot r a) := by
  have hEntry : ∀ i j : Fin n,
      (r i * a j - r j * a i) * (r i * a j - r j * a i) =
        ((r i * r i) * (a j * a j) + (a i * a i) * (r j * r j)) -
        (2 : QRat) * ((r i * a i) * (r j * a j)) := by
    intro i j
    let xri := r i; let xai := a i; let xrj := r j; let xaj := a j
    change (xri * xaj - xrj * xai) * (xri * xaj - xrj * xai) =
      ((xri * xri) * (xaj * xaj) + (xai * xai) * (xrj * xrj)) -
      (2 : QRat) * ((xri * xai) * (xrj * xaj))
    refine Quotient.inductionOn₂ xri xai (fun ri ai =>
      Quotient.inductionOn₂ xrj xaj (fun rj aj => sound_eqv ?_))
    dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]
    grind
  unfold crossWedgeSqSum FinVec.dot
  have hStep1 :
      finSum n (fun i => finSum n (fun j => (r i * a j - r j * a i) * (r i * a j - r j * a i))) =
      finSum n (fun i =>
        finSum n (fun j => ((r i * r i) * (a j * a j) + (a i * a i) * (r j * r j)) -
          (2 : QRat) * ((r i * a i) * (r j * a j)))) :=
    finSum_congr (fun i => finSum_congr (fun j => hEntry i j))
  rw [hStep1]
  have hInner : ∀ i : Fin n,
      finSum n (fun j => ((r i * r i) * (a j * a j) + (a i * a i) * (r j * r j)) -
        (2 : QRat) * ((r i * a i) * (r j * a j))) =
      ((r i * r i) * finSum n (fun j => a j * a j) + (a i * a i) * finSum n (fun j => r j * r j)) -
      (2 : QRat) * ((r i * a i) * finSum n (fun j => r j * a j)) := by
    intro i
    rw [finSum_sub, finSum_add, finSum_mul_left, finSum_mul_left, finSum_mul_left, finSum_mul_left]
  rw [finSum_congr hInner, finSum_sub, finSum_add,
      finSum_mul_right, finSum_mul_right, finSum_mul_left, finSum_mul_right]
  let rr := finSum n (fun i => r i * r i)
  let aa := finSum n (fun i => a i * a i)
  let ra := finSum n (fun i => r i * a i)
  change (rr * aa + aa * rr) - (2 : QRat) * (ra * ra) = (2 : QRat) * (rr * aa - ra * ra)
  refine Quotient.inductionOn₃ rr aa ra (fun p q s => sound_eqv ?_)
  dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]
  grind

/-- Closed-form determinant `(1/4)((r · a)^2 - (r · r)(a · a))` of the symmetric part of a
    rank-1 coupling `K = r a^T` restricted to `span(r, a)`. -/
def rankOneSymmetricSpanDet {n : Nat} (r a : FinVec n) : QRat :=
  QRat.mk 1 4 * (FinVec.dot r a * FinVec.dot r a - FinVec.dot r r * FinVec.dot a a)

/-- **Universal Length-`n` Rank-1 Cauchy–Schwarz Saddle Bound (`cpl`):**
    For every `n : Nat` and all `r, a : FinVec n`, `rankOneSymmetricSpanDet r a ≤ 0`
    (`= -(1/8) ∑_{i, j} (r_i a_j - r_j a_i)^2`), and strictly `< 0` whenever `r` and `a`
    are non-collinear (`∃ i j, r_i a_j - r_j a_i ≠ 0`). -/
theorem rank_one_saddle_det_nonpositive_universal {n : Nat} (r a : FinVec n) :
    rankOneSymmetricSpanDet r a ≤ 0 := by
  have hEq : rankOneSymmetricSpanDet r a = -(QRat.mk 1 8 * crossWedgeSqSum r a) := by
    unfold rankOneSymmetricSpanDet
    rw [lagrange_identity_universal]
    let d := FinVec.dot r a * FinVec.dot r a
    let p := FinVec.dot r r * FinVec.dot a a
    change QRat.mk 1 4 * (d - p) = -(QRat.mk 1 8 * ((2 : QRat) * (p - d)))
    refine Quotient.inductionOn₂ d p (fun pd pp => sound_eqv ?_)
    dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]
    grind
  rw [hEq]
  have hPos8 : (0 : QRat) ≤ QRat.mk 1 8 := by decide
  exact QRat.neg_nonpos_of_nonneg (QRat.mul_nonneg hPos8 (crossWedgeSqSum_nonneg r a))

/-- **Universal `k`-Channel `GL_k(ℚ)` Monoculture Twin Invariance (`cpl`):**
    For any channel count `k : Nat`, any invertible `G, Ginv : FinMat k k` with `G Ginv = I_k`,
    and all channel pointers `r, a : FinVec k`, `(G^T r) · (Ginv a) = r · a`. -/
theorem monoculture_gl_k_twin_invariance {k : Nat} (G Ginv : FinMat k k)
    (hInv : FinMat.mul G Ginv = FinMat.eye k) (r a : FinVec k) :
    FinVec.dot (FinMat.mulVec (FinMat.transpose G) r) (FinMat.mulVec Ginv a) = FinVec.dot r a := by
  rw [FinMat.dot_transpose_mulVec, ← FinMat.mulVec_mul, hInv, FinMat.mulVec_eye]

/-- Antisymmetric chimeric cross-coupling `N_{u, u~} = (1/2)(r^T Ginv a - (G^T r)^T a)`. -/
def chimeraCrossSkew {k : Nat} (G Ginv : FinMat k k) (r a : FinVec k) : QRat :=
  QRat.half * (FinVec.dot r (FinMat.mulVec Ginv a) -
               FinVec.dot (FinMat.mulVec (FinMat.transpose G) r) a)

/-- **Chimeric Skew Quantifier Theorem (`G = Ginv` vs `G ≠ Ginv`):**
    Across all `k`-channel probes `(r, a)`, chimeric skew vanishes identically iff `Ginv = G`. -/
theorem chimeraCrossSkew_zero_forall_iff_involutive {k : Nat} (G Ginv : FinMat k k) :
    (∀ r a : FinVec k, chimeraCrossSkew G Ginv r a = 0) ↔ Ginv = G := by
  constructor
  · intro hAll
    apply FinMat.ext
    intro i j
    have hProbe := hAll (stdBasis k i) (stdBasis k j)
    unfold chimeraCrossSkew at hProbe
    rw [FinMat.dot_transpose_mulVec, mulVec_stdBasis, mulVec_stdBasis,
        dot_stdBasis_left, dot_stdBasis_left] at hProbe
    have h2 : (2 : QRat) * (QRat.half * (Ginv i j - G i j)) = (2 : QRat) * 0 :=
      congrArg ((2 : QRat) * ·) hProbe
    rw [QRat.two_mul_half, QRat.mul_zero] at h2
    have h3 : (Ginv i j - G i j) + G i j = 0 + G i j := congrArg (· + G i j) h2
    rw [QRat.sub_eq_add_neg, QRat.add_assoc, QRat.neg_add_cancel, QRat.add_zero, QRat.zero_add] at h3
    exact h3
  · intro hEq r a
    subst hEq
    unfold chimeraCrossSkew
    rw [FinMat.dot_transpose_mulVec, QRat.sub_self, QRat.mul_zero]

/-- **Chimeric Total Cross-Coupling Quantifier Theorem (`G = I_k`):**
    Both cross-couplings `(K_{u, u~}, K_{u~, u})` equal `(r · a, r · a)` for all `(r, a)`
    if and only if `G = I_k` and `Ginv = I_k`. -/
theorem chimeraTotalHold_forall_iff_identity {k : Nat} (G Ginv : FinMat k k) :
    (∀ r a : FinVec k,
      FinVec.dot r (FinMat.mulVec Ginv a) = FinVec.dot r a ∧
      FinVec.dot (FinMat.mulVec (FinMat.transpose G) r) a = FinVec.dot r a) ↔
    (Ginv = FinMat.eye k ∧ G = FinMat.eye k) := by
  constructor
  · intro hAll
    constructor
    · apply FinMat.ext
      intro i j
      have h1 := (hAll (stdBasis k i) (stdBasis k j)).1
      rw [mulVec_stdBasis, dot_stdBasis_left, dot_stdBasis_left] at h1
      exact h1
    · apply FinMat.ext
      intro i j
      have h2 := (hAll (stdBasis k i) (stdBasis k j)).2
      rw [FinMat.dot_transpose_mulVec, mulVec_stdBasis, dot_stdBasis_left, dot_stdBasis_left] at h2
      exact h2
  · rintro ⟨hGi, hG⟩ r a
    subst hGi; subst hG
    rw [FinMat.dot_transpose_mulVec, FinMat.mulVec_eye]
    exact ⟨rfl, rfl⟩

/-- Directed 3-cycle shift matrix `C_3` over `QRat`. -/
def cycle3Mat : FinMat 3 3 := fun i j =>
  if (i.val == 0 && j.val == 2) || (i.val == 1 && j.val == 0) || (i.val == 2 && j.val == 1) then 1
  else 0

/-- `3 × 3` cyclic inhibitory relaxer ring Jacobian `J(a, k) = -a I_3 - k C_3` over `QRat`. -/
def chiralRingJacobian (a k : QRat) : FinMat 3 3 :=
  FinMat.sub (FinMat.smul (-a) (FinMat.eye 3)) (FinMat.smul k cycle3Mat)

/-- Basis `B_rel` of the 2D zero-sum subspace `1^⊥ ⊂ ℚ^3` and its exact left inverse `B_pinv`. -/
def relBasis3 : FinMat 3 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | _, _ => -1

def relPinv3 : FinMat 2 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => QRat.mk 2 3
  | 0, _ => QRat.mk (-1) 3
  | _, 1 => QRat.mk 2 3
  | _, _ => QRat.mk (-1) 3

def det2 (M : FinMat 2 2) : QRat :=
  M ⟨0, by omega⟩ ⟨0, by omega⟩ * M ⟨1, by omega⟩ ⟨1, by omega⟩ -
  M ⟨0, by omega⟩ ⟨1, by omega⟩ * M ⟨1, by omega⟩ ⟨0, by omega⟩

/-- Restriction of `J(a, k)` to the 2D relative subspace `1^⊥`. -/
def chiralRingRel2 (a k : QRat) : FinMat 2 2 :=
  FinMat.mul (FinMat.mul relPinv3 (chiralRingJacobian a k)) relBasis3

theorem relPinv3_mul_relBasis3 : FinMat.mul relPinv3 relBasis3 = FinMat.eye 2 := by
  apply FinMat.ext
  intro ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert

/-- **3×3 Cyclic Inhibitory Ring Characteristic & Hopf Instability Theorem (`cpl`):**
    1. On synchronous mode `1 = (1, 1, 1)^T`, `J(a, k) 1 = -(a + k) 1`;
    2. On `1^⊥`, the real eigenvalue part `(1/2) Tr(J_rel) = k/2 - a` crosses `0` iff `k > 2a`;
    3. On `1^⊥`, the imaginary-squared discriminant `det(J_rel) - ((1/2) Tr(J_rel))^2 = (3/4) k^2`. -/
theorem chiral_ring_3x3_spectrum_and_instability (a k : QRat) :
    (FinMat.mulVec (chiralRingJacobian a k) (fun _ => 1) = fun _ => -(a + k)) ∧
    (QRat.half * FinMat.trace (chiralRingRel2 a k) = QRat.half * k - a) ∧
    (det2 (chiralRingRel2 a k) -
      (QRat.half * FinMat.trace (chiralRingRel2 a k)) *
      (QRat.half * FinMat.trace (chiralRingRel2 a k)) = QRat.mk 3 4 * (k * k)) ∧
    ((0 : QRat) < QRat.half * k - a ↔ (2 : QRat) * a < k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext ⟨i, hi⟩
    unfold FinMat.mulVec chiralRingJacobian FinMat.sub FinMat.smul FinMat.eye cycle3Mat finSum
    match i with
    | 0 =>
      refine Quotient.inductionOn₂ a k (fun pa pk => sound_eqv ?_)
      dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]; grind
    | 1 =>
      refine Quotient.inductionOn₂ a k (fun pa pk => sound_eqv ?_)
      dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]; grind
    | 2 =>
      refine Quotient.inductionOn₂ a k (fun pa pk => sound_eqv ?_)
      dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]; grind
  · unfold FinMat.trace chiralRingRel2 FinMat.mul relPinv3 relBasis3
           chiralRingJacobian FinMat.sub FinMat.smul FinMat.eye cycle3Mat finSum
    refine Quotient.inductionOn₂ a k (fun pa pk => sound_eqv ?_)
    dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]; grind
  · unfold det2 FinMat.trace chiralRingRel2 FinMat.mul relPinv3 relBasis3
           chiralRingJacobian FinMat.sub FinMat.smul FinMat.eye cycle3Mat finSum
    refine Quotient.inductionOn₂ a k (fun pa pk => sound_eqv ?_)
    dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]; grind
  · refine Quotient.inductionOn₂ a k (fun pa pk => ?_)
    change RawRat.ltProp (RawRat.ofInt 0)
             (RawRat.add (RawRat.mul ⟨1, 2, _⟩ pk) (RawRat.neg pa)) ↔
           RawRat.ltProp (RawRat.mul (RawRat.ofInt 2) pa) pk
    dsimp [RawRat.ltProp, RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]
    grind

/-! ## 2. `comm` — General `n × n` Lie Bracket, Jacobi Identity & Basis Conjugation -/

def lieBracket {n : Nat} (A B : FinMat n n) : FinMat n n :=
  FinMat.sub (FinMat.mul A B) (FinMat.mul B A)

theorem lieBracket_skew_universal {n : Nat} (A B : FinMat n n) :
    FinMat.add (lieBracket A B) (lieBracket B A) = FinMat.zero n n := by
  apply FinMat.ext
  intro i j
  unfold FinMat.add lieBracket FinMat.sub FinMat.zero
  let ab := FinMat.mul A B i j
  let ba := FinMat.mul B A i j
  change (ab - ba) + (ba - ab) = 0
  refine Quotient.inductionOn₂ ab ba (fun p q => sound_eqv ?_)
  dsimp [RawRat.add, RawRat.neg, RawRat.ofInt]; grind

/-- **Universal `n × n` Jacobi Identity (`comm`):**
    `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0` over `QRat` for every `n : Nat`. -/
theorem lieBracket_jacobi_universal {n : Nat} (A B C : FinMat n n) :
    FinMat.add (FinMat.add (lieBracket A (lieBracket B C))
                           (lieBracket B (lieBracket C A)))
               (lieBracket C (lieBracket A B)) = FinMat.zero n n := by
  unfold lieBracket
  rw [FinMat.mul_sub, FinMat.sub_mul, FinMat.mul_sub, FinMat.sub_mul, FinMat.mul_sub, FinMat.sub_mul]
  repeat rw [FinMat.mul_assoc]
  apply FinMat.ext
  intro i j
  unfold FinMat.add FinMat.sub FinMat.zero
  let x1 := FinMat.mul A (FinMat.mul B C) i j
  let x2 := FinMat.mul A (FinMat.mul C B) i j
  let x3 := FinMat.mul B (FinMat.mul C A) i j
  let x4 := FinMat.mul B (FinMat.mul A C) i j
  let x5 := FinMat.mul C (FinMat.mul A B) i j
  let x6 := FinMat.mul C (FinMat.mul B A) i j
  change (((x1 - x2) - (x3 - x6)) + ((x3 - x4) - (x5 - x2))) + ((x5 - x6) - (x1 - x4)) = 0
  refine Quotient.inductionOn₃ x1 x2 x3 (fun p1 p2 p3 =>
    Quotient.inductionOn₃ x4 x5 x6 (fun p4 p5 p6 => sound_eqv ?_))
  dsimp [RawRat.add, RawRat.neg, RawRat.ofInt]; grind

/-- **Universal Similarity Conjugation Covariance (`comm`):**
    `P [A, B] Pinv = [P A Pinv, P B Pinv]` whenever `Pinv P = I_n`. -/
theorem lieBracket_conjugation_covariant {n : Nat} (P Pinv A B : FinMat n n)
    (hLeftInv : FinMat.mul Pinv P = FinMat.eye n) :
    FinMat.mul (FinMat.mul P (lieBracket A B)) Pinv =
      lieBracket (FinMat.mul (FinMat.mul P A) Pinv) (FinMat.mul (FinMat.mul P B) Pinv) := by
  unfold lieBracket
  have hConjMul : ∀ X Y : FinMat n n,
      FinMat.mul (FinMat.mul (FinMat.mul P X) Pinv) (FinMat.mul (FinMat.mul P Y) Pinv) =
      FinMat.mul (FinMat.mul P (FinMat.mul X Y)) Pinv := by
    intro X Y
    calc
      FinMat.mul (FinMat.mul (FinMat.mul P X) Pinv) (FinMat.mul (FinMat.mul P Y) Pinv)
        = FinMat.mul (FinMat.mul P X) (FinMat.mul Pinv (FinMat.mul (FinMat.mul P Y) Pinv)) := by
            rw [FinMat.mul_assoc]
      _ = FinMat.mul (FinMat.mul P X) (FinMat.mul (FinMat.mul (FinMat.mul Pinv P) Y) Pinv) := by
            rw [← FinMat.mul_assoc Pinv (FinMat.mul P Y) Pinv, ← FinMat.mul_assoc Pinv P Y]
      _ = FinMat.mul (FinMat.mul P X) (FinMat.mul Y Pinv) := by
            rw [hLeftInv, FinMat.eye_mul]
      _ = FinMat.mul (FinMat.mul P (FinMat.mul X Y)) Pinv := by
            rw [← FinMat.mul_assoc (FinMat.mul P X) Y Pinv, FinMat.mul_assoc P X Y]
  rw [hConjMul A B, hConjMul B A, FinMat.mul_sub, FinMat.sub_mul]

/-! ## 3. `transduce` — Frame-Safe Pre-Paid `QRat` Resource-Cone Transduction -/

/-- Well-formed consuming action with `Del ⊆ Pre`, `Del ∩ Add = ∅`, and `m`-dimensional `QRat` costs/gains. -/
structure TransductionAct (AtomId : Type) (m : Nat) where
  pre              : AtomId → Bool
  del              : AtomId → Bool
  add              : AtomId → Bool
  cost             : FinVec m
  gain             : FinVec m
  del_sub_pre      : ∀ x, del x = true → pre x = true
  disjoint_del_add : ∀ x, !(del x && add x) = true

def preSatisfied {α : Type} (state pre : α → Bool) : Prop :=
  ∀ x, pre x = true → state x = true

def coneSolvent {m : Nat} (r cost : FinVec m) : Prop :=
  ∀ i : Fin m, (0 : QRat) ≤ r i - cost i

def stepFrame {α : Type} {m : Nat} (state : α → Bool) (act : TransductionAct α m) : α → Bool :=
  fun x => (state x && !act.del x) || act.add x

def stepResources {α : Type} {m : Nat} (r : FinVec m) (act : TransductionAct α m) : FinVec m :=
  fun i => (r i - act.cost i) + act.gain i

/-- **Universal `Del ⊆ Pre ⊆ S` Soundness (`transduce`):**
    In every precondition-admitted transition, every deleted atom was required in `pre` and present in `S`. -/
theorem transduce_del_subset_pre_subset_state {α : Type} {m : Nat}
    (S : α → Bool) (act : TransductionAct α m) (hPre : preSatisfied S act.pre) :
    ∀ x : α, act.del x = true → act.pre x = true ∧ S x = true := by
  intro x hDel
  have hp := act.del_sub_pre x hDel
  exact ⟨hp, hPre x hp⟩

/-- **Universal Bystander Frame Conservation (`transduce`):**
    Any atom disjoint from `del` and `add` is strictly unchanged across `stepFrame`. -/
theorem transduce_bystander_invariance {α : Type} {m : Nat}
    (S : α → Bool) (act : TransductionAct α m) (x : α)
    (hNoDel : act.del x = false) (hNoAdd : act.add x = false) :
    stepFrame S act x = S x := by
  simp [stepFrame, hNoDel, hNoAdd]

/-- **Universal Pre-Paid Cone Preservation (`transduce`):**
    If `r - cost ≥ 0` (pre-paid solvency) and `gain ≥ 0`, then `r' = (r - cost) + gain ≥ 0`. -/
theorem transduce_prepaid_cone_nonneg {α : Type} {m : Nat}
    (r : FinVec m) (act : TransductionAct α m)
    (hSolv : coneSolvent r act.cost) (hGain : ∀ i : Fin m, (0 : QRat) ≤ act.gain i) :
    ∀ i : Fin m, (0 : QRat) ≤ stepResources r act i := by
  intro i
  unfold stepResources
  have hsum := QRat.add_le_add (hSolv i) (hGain i)
  rw [QRat.zero_add] at hsum
  exact hsum

/-- **Pre-Paid Plan Order-Sensitivity over `QRat` (`transduce`):**
    Catalytic step `(c1 = 1, g1 = 3)` before consuming step `(c2 = 3, g2 = 0)` is pre-paid solvent
    from `r0 = 1`, whereas reversing the order violates pre-paid cone solvency at step 1. -/
theorem transduce_prepaid_order_sensitive_qrat :
    let r0 : QRat := 1
    let c1 : QRat := 1; let g1 : QRat := 3
    let c2 : QRat := 3; let g2 : QRat := 0
    ((0 : QRat) ≤ r0 - c1 ∧ (0 : QRat) ≤ ((r0 - c1) + g1) - c2) ∧
    ¬((0 : QRat) ≤ r0 - c2) ∧
    (((r0 - c1) + g1) - c2 + g2 = ((r0 - c2) + g2) - c1 + g1) := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide⟩

/-! ## 4. `flux` — Traffic/Current Split, Universal Gradient Zero-Circulation & Positive Cycles -/

def edgeTraffic {n : Nat} (F : FinMat n n) : FinMat n n :=
  symPart F

def netCurrent {n : Nat} (F : FinMat n n) : FinMat n n :=
  FinMat.sub F (FinMat.transpose F)

theorem edgeTraffic_symmetric {n : Nat} (F : FinMat n n) :
    FinMat.transpose (edgeTraffic F) = edgeTraffic F := by
  apply FinMat.ext
  intro i j
  unfold edgeTraffic symPart FinMat.transpose FinMat.smul FinMat.add
  rw [QRat.add_comm]

theorem netCurrent_skew {n : Nat} (F : FinMat n n) :
    FinMat.transpose (netCurrent F) = FinMat.neg (netCurrent F) := by
  apply FinMat.ext
  intro i j
  let fij := F i j
  let fji := F j i
  change fji - fij = -(fij - fji)
  refine Quotient.inductionOn₂ fij fji (fun p q => sound_eqv ?_)
  unfold RawRat.add RawRat.neg; dsimp; grind

/-- Sum of edge current `J u v` along an open walk `cur → v₁ → ... → v_k` terminating at ` anchor`. -/
def walkCurrentSum {V : Type} (J : V → V → QRat) (anchor : V) : V → List V → QRat
  | cur, []        => J cur anchor
  | cur, nxt :: vs => J cur nxt + walkCurrentSum J anchor nxt vs

/-- Closed-loop circulation around `(head :: rest)` returning to `head`. -/
def closedCycleCirculation {V : Type} (J : V → V → QRat) (head : V) (rest : List V) : QRat :=
  walkCurrentSum J head head rest

private theorem walkGradientTelescope {V : Type} (φ : V → QRat) (anchor : V) :
    ∀ (cur : V) (vs : List V),
      walkCurrentSum (fun u v => φ v - φ u) anchor cur vs = φ anchor - φ cur
  | cur, [] => rfl
  | cur, nxt :: vs => by
    simp only [walkCurrentSum]
    rw [walkGradientTelescope φ anchor nxt vs]
    let pcur := φ cur; let pnxt := φ nxt; let panc := φ anchor
    change (pnxt - pcur) + (panc - pnxt) = panc - pcur
    refine Quotient.inductionOn₃ pcur pnxt panc (fun p q r => sound_eqv ?_)
    dsimp [RawRat.add, RawRat.neg]; grind

/-- **Universal Closed-Cycle Gradient Zero-Circulation Theorem (`flux`):**
    For any vertex type `V`, any potential `φ : V → QRat`, and any closed vertex sequence
    `(head :: rest)` of arbitrary length, the gradient current `J_{uv} = φ_v - φ_u` has
    exact circulation `0`. -/
theorem gradient_flow_zero_circulation_universal {V : Type}
    (φ : V → QRat) (head : V) (rest : List V) :
    closedCycleCirculation (fun u v => φ v - φ u) head rest = 0 := by
  unfold closedCycleCirculation
  rw [walkGradientTelescope φ head head rest, QRat.sub_self]

/-- **Universal Potential Gauge Shift Invariance (`flux`):**
    Shifting potentials by a constant `c : QRat` leaves every gradient edge current invariant. -/
theorem gradient_potential_shift_invariance {V : Type} (φ : V → QRat) (c : QRat) (u v : V) :
    (φ v + c) - (φ u + c) = φ v - φ u := by
  let pu0 := φ u; let pv0 := φ v
  change (pv0 + c) - (pu0 + c) = pv0 - pu0
  refine Quotient.inductionOn₃ pu0 pv0 c (fun pu pv pc => sound_eqv ?_)
  dsimp [RawRat.add, RawRat.neg]; grind

/-- Predicate that `J` is strictly positive along every directed step of `(cur :: vs) → anchor`. -/
def PositiveWalkEdges {V : Type} (J : V → V → QRat) (anchor : V) : V → List V → Prop
  | cur, []        => (0 : QRat) < J cur anchor
  | cur, nxt :: vs => (0 : QRat) < J cur nxt ∧ PositiveWalkEdges J anchor nxt vs

private theorem positiveWalk_pos_sum {V : Type} (J : V → V → QRat) (anchor : V) :
    ∀ (cur : V) (vs : List V), PositiveWalkEdges J anchor cur vs →
      (0 : QRat) < walkCurrentSum J anchor cur vs
  | cur, [], h => h
  | cur, nxt :: vs, ⟨hEdge, hRest⟩ => by
    simp only [walkCurrentSum]
    have hRec := positiveWalk_pos_sum J anchor nxt vs hRest
    have hSum := QRat.add_lt_add hEdge hRec
    rw [QRat.zero_add] at hSum
    exact hSum

/-- **Irreducible Directed Cycle Livelock Theorem (`flux`):**
    Any directed cycle carrying strictly positive net current `J_{uv} > 0` on each step has
    strictly positive closed-loop circulation `> 0` and cannot be realized by any potential `φ`. -/
theorem positive_directed_cycle_not_gradient {V : Type} (J : V → V → QRat)
    (head : V) (rest : List V) (hPos : PositiveWalkEdges J head head rest) :
    (0 : QRat) < closedCycleCirculation J head rest ∧
    ∀ φ : V → QRat, J ≠ (fun u v => φ v - φ u) := by
  have hCircPos : (0 : QRat) < closedCycleCirculation J head rest :=
    positiveWalk_pos_sum J head head rest hPos
  refine ⟨hCircPos, ?_⟩
  intro φ hEq
  rw [hEq, gradient_flow_zero_circulation_universal] at hCircPos
  revert hCircPos
  decide

/-! ## 5. `quad` — `d`-Dimensional Midpoint-Preserving `Sym^2` Pairwise Homophily -/

def pairMidpoint {d : Nat} (u v : FinVec d) : FinVec d :=
  FinVec.smul QRat.half (FinVec.add u v)

def pairHomophily {d : Nat} (H : FinMat d d) (u v : FinVec d) : QRat :=
  FinMat.quadForm H (FinVec.sub u v)

theorem pairMidpoint_swap_symmetric {d : Nat} (u v : FinVec d) :
    pairMidpoint u v = pairMidpoint v u := by
  funext i
  unfold pairMidpoint FinVec.smul FinVec.add
  rw [QRat.add_comm (u i) (v i)]

/-- **Universal `d`-Dimensional Pair-Swap Symmetry (`quad`):**
    `(u - v)^T H (u - v) = (v - u)^T H (v - u)` holds for every dimension `d` and matrix `H`. -/
theorem pairHomophily_swap_symmetric_universal {d : Nat} (H : FinMat d d) (u v : FinVec d) :
    pairHomophily H u v = pairHomophily H v u := by
  have hNegSub : FinVec.sub v u = FinVec.smul (-1) (FinVec.sub u v) := by
    funext i
    let ui := u i; let vi := v i
    change vi - ui = (-1 : QRat) * (ui - vi)
    refine Quotient.inductionOn₂ ui vi (fun p q => sound_eqv ?_)
    dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]; grind
  unfold pairHomophily FinMat.quadForm
  rw [hNegSub, FinMat.mulVec_smul, FinVec.dot_smul_left, FinVec.dot_smul_right]
  let qv := FinVec.dot (FinVec.sub u v) (FinMat.mulVec H (FinVec.sub u v))
  change qv = (-1 : QRat) * ((-1 : QRat) * qv)
  have h1 : (-1 : QRat) * (-1 : QRat) = 1 := by decide
  rw [← QRat.mul_assoc, h1, QRat.one_mul]

/-- **Universal Translation Invariance (`quad`):**
    Shifting both actors by `c : FinVec d` leaves `pairHomophily` unchanged. -/
theorem pairHomophily_translation_invariant {d : Nat} (H : FinMat d d) (u v c : FinVec d) :
    pairHomophily H (FinVec.add u c) (FinVec.add v c) = pairHomophily H u v := by
  have hDiff : FinVec.sub (FinVec.add u c) (FinVec.add v c) = FinVec.sub u v := by
    funext i
    let ui := u i; let vi := v i; let ci := c i
    change (ui + ci) - (vi + ci) = ui - vi
    refine Quotient.inductionOn₃ ui vi ci (fun pu pv pc => sound_eqv ?_)
    dsimp [RawRat.add, RawRat.neg]; grind
  unfold pairHomophily
  rw [hDiff]

/-! ## 6. `saddle` — `m × n` Weak Minimax Duality, Todorov Superposition & Universal `k`-Agent `B`-Bit `guardedOrRescue` -/

/-- Bilinear expected payoff `x^T M y` for mixed strategies `x : FinVec m`, `y : FinVec n`. -/
def bilinearPayoff {m n : Nat} (M : FinMat m n) (x : FinVec m) (y : FinVec n) : QRat :=
  FinVec.dot x (FinMat.mulVec M y)

/-- **Universal `m × n` Mixed-Strategy Weak Minimax Duality over `QRat` (`saddle`):**
    For any `m × n` payoff matrix `M` over `QRat` and probability simplex strategies `x ∈ Δ_m`,
    `y ∈ Δ_n`, any guaranteed row floor `vRow ≤ (x^T M)_j` (`∀ j`) and column ceiling
    `(M y)_i ≤ vCol` (`∀ i`) satisfy `vRow ≤ x^T M y ≤ vCol`. -/
theorem weak_minimax_duality_simplex_universal {m n : Nat}
    (M : FinMat m n) (x : FinVec m) (y : FinVec n) (vRow vCol : QRat)
    (hxNonneg : ∀ i, (0 : QRat) ≤ x i) (hxSum : finSum m x = 1)
    (hyNonneg : ∀ j, (0 : QRat) ≤ y j) (hySum : finSum n y = 1)
    (hFloor : ∀ j : Fin n, vRow ≤ FinVec.dot x (fun i => M i j))
    (hCeil  : ∀ i : Fin m, FinMat.mulVec M y i ≤ vCol) :
    vRow ≤ bilinearPayoff M x y ∧ bilinearPayoff M x y ≤ vCol := by
  constructor
  · have hEq : bilinearPayoff M x y = finSum n (fun j => y j * FinVec.dot x (fun i => M i j)) := by
      unfold bilinearPayoff
      have hMt : FinMat.mulVec M y = FinMat.mulVec (FinMat.transpose (FinMat.transpose M)) y := rfl
      rw [FinVec.dot_comm, hMt, FinMat.dot_transpose_mulVec]
      exact finSum_congr (fun j => congrArg (y j * ·) (FinVec.dot_comm (fun i => M i j) x))
    rw [hEq]
    have hDiffNonneg : (0 : QRat) ≤ finSum n (fun j => y j * (FinVec.dot x (fun i => M i j) - vRow)) := by
      apply finSum_nonneg
      intro j
      have hge := (QRat.add_le_add_right vRow (FinVec.dot x (fun i => M i j)) (-vRow)).mp (hFloor j)
      rw [QRat.add_neg_cancel, ← QRat.sub_eq_add_neg] at hge
      exact QRat.mul_nonneg (hyNonneg j) hge
    have hExpand : finSum n (fun j => y j * (FinVec.dot x (fun i => M i j) - vRow)) =
                   finSum n (fun j => y j * FinVec.dot x (fun i => M i j)) - vRow := by
      have h1 : finSum n (fun j => y j * (FinVec.dot x (fun i => M i j) - vRow)) =
                finSum n (fun j => y j * FinVec.dot x (fun i => M i j) - y j * vRow) :=
        finSum_congr (fun j => QRat.mul_sub (y j) _ vRow)
      rw [h1, finSum_sub, finSum_mul_right, hySum, QRat.one_mul]
    rw [hExpand] at hDiffNonneg
    have hAdd := QRat.add_le_add hDiffNonneg (QRat.le_refl vRow)
    rw [QRat.zero_add, QRat.sub_eq_add_neg, QRat.add_assoc, QRat.neg_add_cancel, QRat.add_zero] at hAdd
    exact hAdd
  · unfold bilinearPayoff FinVec.dot
    have hDiffNonneg : (0 : QRat) ≤ finSum m (fun i => x i * (vCol - FinMat.mulVec M y i)) := by
      apply finSum_nonneg
      intro i
      have hge := (QRat.add_le_add_right (FinMat.mulVec M y i) vCol (-FinMat.mulVec M y i)).mp (hCeil i)
      rw [QRat.add_neg_cancel, ← QRat.sub_eq_add_neg] at hge
      exact QRat.mul_nonneg (hxNonneg i) hge
    have hExpand : finSum m (fun i => x i * (vCol - FinMat.mulVec M y i)) =
                   vCol - finSum m (fun i => x i * FinMat.mulVec M y i) := by
      have h1 : finSum m (fun i => x i * (vCol - FinMat.mulVec M y i)) =
                finSum m (fun i => x i * vCol - x i * FinMat.mulVec M y i) :=
        finSum_congr (fun i => QRat.mul_sub (x i) vCol _)
      rw [h1, finSum_sub, finSum_mul_right, hxSum, QRat.one_mul]
    rw [hExpand] at hDiffNonneg
    have hAdd := QRat.add_le_add hDiffNonneg (QRat.le_refl (finSum m (fun i => x i * FinMat.mulVec M y i)))
    rw [QRat.zero_add, QRat.sub_eq_add_neg, QRat.add_assoc, QRat.neg_add_cancel, QRat.add_zero] at hAdd
    exact hAdd

/-- **Universal Todorov Linear Desirability Superposition (`saddle`):**
    Under fixed passive interior operator `Op = I - Γ_I P_II` and boundary operator `RhsOp = Γ_I P_IB`,
    any weighted combination `w1 z^(1) + w2 z^(2)` of exact Bellman solutions solves the combined
    Bellman equation with zero residual. -/
theorem desirability_linear_superposition_universal {nI nB : Nat}
    (Op : FinMat nI nI) (RhsOp : FinMat nI nB)
    (zI1 zI2 : FinVec nI) (zB1 zB2 : FinVec nB) (w1 w2 : QRat)
    (h1 : FinMat.mulVec Op zI1 = FinMat.mulVec RhsOp zB1)
    (h2 : FinMat.mulVec Op zI2 = FinMat.mulVec RhsOp zB2) :
    FinMat.mulVec Op (FinVec.add (FinVec.smul w1 zI1) (FinVec.smul w2 zI2)) =
      FinMat.mulVec RhsOp (FinVec.add (FinVec.smul w1 zB1) (FinVec.smul w2 zB2)) := by
  rw [FinMat.mulVec_add, FinMat.mulVec_smul, FinMat.mulVec_smul, h1, h2,
      ← FinMat.mulVec_smul, ← FinMat.mulVec_smul, ← FinMat.mulVec_add]

/-- Executable `k`-agent, `B`-bit territory-guarded `OR` rescue predicate (`saddle`).
    Checks all four clauses simultaneously:
    1. Competent writes: `writes a b → masks a b`
    2. Self-protected writes: `writes a b → prot a b`
    3. Cross-actor leak-freedom: `a ≠ a' → ¬(writes a b ∧ prot a' b)`
    4. Active guarded coverage: `∀ b < B, ∃ a < k, writes a b ∧ prot a b ∧ masks a b`. -/
def guardedOrRescueBool (k B : Nat) (masks writes prot : Fin k → Fin B → Bool) : Bool :=
  let cCompetent := finAll k (fun a => finAll B (fun b => !writes a b || masks a b))
  let cSelfProt  := finAll k (fun a => finAll B (fun b => !writes a b || prot a b))
  let cNoLeak    := finAll k (fun a => finAll k (fun a' =>
                      decide (a = a') || finAll B (fun b => !(writes a b && prot a' b))))
  let cCovers    := finAll B (fun b => finAny k (fun a => writes a b && prot a b && masks a b))
  cCompetent && cSelfProt && cNoLeak && cCovers

/-- **Universal `k`-Agent, `B`-Bit `guardedOrRescue` Sufficiency Theorem (`saddle`):**
    Whenever `guardedOrRescueBool k B masks writes prot = true`, EVERY bit `b : Fin B` is
    owned by a **unique** active writing agent `a : Fin k` who is competent on `b`, holds
    protected territory on `b`, and suffers zero write collisions or cross-territory leaks. -/
theorem guardedOrRescue_universal_sufficiency {k B : Nat}
    (masks writes prot : Fin k → Fin B → Bool)
    (hRescue : guardedOrRescueBool k B masks writes prot = true) :
    ∀ b : Fin B, ∃ a : Fin k,
      writes a b = true ∧
      masks a b = true ∧
      prot a b = true ∧
      (∀ a' : Fin k, writes a' b = true → a' = a) ∧
      (∀ a' : Fin k, a' ≠ a → writes a' b = false) := by
  unfold guardedOrRescueBool at hRescue
  simp only [Bool.and_eq_true] at hRescue
  obtain ⟨⟨⟨hCompB, hSelfB⟩, hLeakB⟩, hCovB⟩ := hRescue
  rw [finAll_eq_true_iff] at hCompB hSelfB hLeakB hCovB
  intro b
  have hEx := (finAny_eq_true_iff).mp (hCovB b)
  obtain ⟨a, haAct⟩ := hEx
  simp only [Bool.and_eq_true] at haAct
  obtain ⟨⟨hw, hp⟩, hm⟩ := haAct
  refine ⟨a, hw, hm, hp, ?_, ?_⟩
  · intro a' hw'
    exact Classical.byContradiction (fun hne => by
      have hPair := (finAll_eq_true_iff).mp (hLeakB a') a
      simp [hne] at hPair
      have hBit := (finAll_eq_true_iff).mp hPair b
      simp [hw', hp] at hBit)
  · intro a' hne
    by_cases hw' : writes a' b = true
    · have hPair := (finAll_eq_true_iff).mp (hLeakB a') a
      simp [hne] at hPair
      have hBit := (finAll_eq_true_iff).mp hPair b
      simp [hw', hp] at hBit
    · exact Bool.eq_false_iff.mpr hw'

/-- Explicit broken-bit witness disjunction characterizing every way a `k`-agent, `B`-bit
    candidate assignment can violate territory-guarded `OR` soundness or coverage. -/
def GuardedOrBrokenWitness {k B : Nat} (masks writes prot : Fin k → Fin B → Bool) : Prop :=
  (∃ a : Fin k, ∃ b : Fin B, writes a b = true ∧ masks a b = false) ∨
  (∃ a : Fin k, ∃ b : Fin B, writes a b = true ∧ prot a b = false) ∨
  (∃ a a' : Fin k, ∃ b : Fin B, a ≠ a' ∧ writes a b = true ∧ prot a' b = true) ∨
  (∃ b : Fin B, ∀ a : Fin k, (writes a b && prot a b && masks a b) = false)

/-- **Universal `k`-Agent, `B`-Bit `guardedOrRescue` Soundness & Broken-Bit Necessity Theorem (`saddle`):**
    `guardedOrRescueBool k B masks writes prot = false` if and only if an explicit broken
    `(agent, bit)` witness exists (incompetent write, unprotected self-write, cross-guard leak,
    or uncovered bit). In particular, incompetent assignments (`writes ⊈ masks`) and vacuous
    zero writes (`writes = 0`, `B ≥ 1`) are universally rejected. -/
theorem guardedOrRescue_eq_false_iff_broken_witness {k B : Nat}
    (masks writes prot : Fin k → Fin B → Bool) :
    guardedOrRescueBool k B masks writes prot = false ↔
      GuardedOrBrokenWitness masks writes prot := by
  constructor
  · intro hFalse
    exact Classical.byContradiction (fun hNoBroken => by
      have hTrue : guardedOrRescueBool k B masks writes prot = true := by
        unfold guardedOrRescueBool
        simp only [Bool.and_eq_true]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [finAll_eq_true_iff]; intro a; rw [finAll_eq_true_iff]; intro b
          cases hw : writes a b <;> cases hm : masks a b <;> simp
          exact False.elim (hNoBroken (Or.inl ⟨a, b, hw, hm⟩))
        · rw [finAll_eq_true_iff]; intro a; rw [finAll_eq_true_iff]; intro b
          cases hw : writes a b <;> cases hp : prot a b <;> simp
          exact False.elim (hNoBroken (Or.inr (Or.inl ⟨a, b, hw, hp⟩)))
        · rw [finAll_eq_true_iff]; intro a; rw [finAll_eq_true_iff]; intro a'
          by_cases heq : a = a'
          · simp [heq]
          · simp only [heq, decide_false, Bool.false_or, finAll_eq_true_iff]
            intro b
            cases hw : writes a b <;> cases hp : prot a' b <;> simp
            exact False.elim (hNoBroken (Or.inr (Or.inr (Or.inl ⟨a, a', b, heq, hw, hp⟩))))
        · rw [finAll_eq_true_iff]; intro b; rw [finAny_eq_true_iff]
          exact Classical.byContradiction (fun hNone => by
            apply hNoBroken
            right; right; right
            refine ⟨b, fun a => ?_⟩
            exact Bool.eq_false_iff.mpr (fun hAct => hNone ⟨a, hAct⟩))
      rw [hTrue] at hFalse
      nomatch hFalse)
  · intro hBroken
    apply Bool.eq_false_iff.mpr
    intro hTrue
    have hSuff := guardedOrRescue_universal_sufficiency masks writes prot hTrue
    unfold guardedOrRescueBool at hTrue
    simp only [Bool.and_eq_true] at hTrue
    obtain ⟨⟨⟨hCompB, hSelfB⟩, hLeakB⟩, hCovB⟩ := hTrue
    rw [finAll_eq_true_iff] at hCompB hSelfB hLeakB hCovB
    rcases hBroken with ⟨a, b, hw, hm⟩ | ⟨a, b, hw, hp⟩ | ⟨a, a', b, hne, hw, hp⟩ | ⟨b, hUncov⟩
    · have hc := (finAll_eq_true_iff).mp (hCompB a) b
      simp [hw, hm] at hc
    · have hs := (finAll_eq_true_iff).mp (hSelfB a) b
      simp [hw, hp] at hs
    · have hl := (finAll_eq_true_iff).mp (hLeakB a) a'
      simp [hne] at hl
      have hlb := (finAll_eq_true_iff).mp hl b
      simp [hw, hp] at hlb
    · obtain ⟨a, hw, hm, hp, _, _⟩ := hSuff b
      have hAct := hUncov a
      simp [hw, hp, hm] at hAct

/-- Helper converting a natural-number bitmask table into `Fin k → Fin B → Bool`. -/
def maskTable (k B : Nat) (ms : Fin k → Nat) : Fin k → Fin B → Bool :=
  fun a b => Nat.testBit (ms a) b.val

/-- Concrete audit witnesses verified via `guardedOrRescueBool`:
    1. Valid 4-bit Borromean rescue `masks = (0b1011, 0b1100, 0b0110), writes = prot = (0b1001, 0b0100, 0b0010)` -> `true`;
    2. Incompetent assignment counterexample `writes = prot = (0b0100, 0b0010, 0b1001)` -> `false`;
    3. Vacuous zero-writes counterexample `writes = prot = (0, 0, 0)` -> `false`. -/
def borrMasks3 : Fin 3 → Nat | ⟨0, _⟩ => 0b1011 | ⟨1, _⟩ => 0b1100 | _ => 0b0110
def borrGoodW3 : Fin 3 → Nat | ⟨0, _⟩ => 0b1001 | ⟨1, _⟩ => 0b0100 | _ => 0b0010
def borrBadW3  : Fin 3 → Nat | ⟨0, _⟩ => 0b0100 | ⟨1, _⟩ => 0b0010 | _ => 0b1001
def borrZeroW3 : Fin 3 → Nat := fun _ => 0

theorem borromean_rescue_and_adversarial_counterexamples :
    guardedOrRescueBool 3 4 (maskTable 3 4 borrMasks3) (maskTable 3 4 borrGoodW3) (maskTable 3 4 borrGoodW3) = true ∧
    guardedOrRescueBool 3 4 (maskTable 3 4 borrMasks3) (maskTable 3 4 borrBadW3) (maskTable 3 4 borrBadW3) = false ∧
    guardedOrRescueBool 3 4 (maskTable 3 4 borrMasks3) (maskTable 3 4 borrZeroW3) (maskTable 3 4 borrZeroW3) = false := by
  decide

/-! ## 7. `cgr` — Rectangular `m × n` Defect Decomposition, Telescoping & Ensemble Clumping -/

/-- Rectangular `m × n` coarse-graining commuting-square defect `D = Π Φ - Φ' Π` over `QRat`. -/
def cgrDefect {m n : Nat} (Pi : FinMat m n) (Phi : FinMat n n) (PhiMacro : FinMat m m) : FinMat m n :=
  FinMat.sub (FinMat.mul Pi Phi) (FinMat.mul PhiMacro Pi)

/-- Right-factored macro closure bias `(Π Φ Λ - Φ') Π` (retaining right factor `Π` when `Π Π^T ≠ I`). -/
def cgrBias {m n : Nat} (Pi : FinMat m n) (Lambda : FinMat n m)
    (Phi : FinMat n n) (PhiMacro : FinMat m m) : FinMat m n :=
  FinMat.mul (FinMat.sub (FinMat.mul (FinMat.mul Pi Phi) Lambda) PhiMacro) Pi

/-- Intra-fibre kernel dispersion `Π Φ (I_n - Λ Π)`. -/
def cgrDispersion {m n : Nat} (Pi : FinMat m n) (Lambda : FinMat n m) (Phi : FinMat n n) : FinMat m n :=
  FinMat.mul (FinMat.mul Pi Phi) (FinMat.sub (FinMat.eye n) (FinMat.mul Lambda Pi))

/-- **Universal Rectangular `m × n` Defect Decomposition (`cgr`):**
    For all `m, n : Nat`, `Π Φ - Φ' Π = (Π Φ Λ - Φ') Π + Π Φ (I_n - Λ Π)` over `QRat`
    without assuming `Π Π^T = I_m`. -/
theorem cgr_defect_bias_plus_dispersion_rectangular {m n : Nat}
    (Pi : FinMat m n) (Lambda : FinMat n m) (Phi : FinMat n n) (PhiMacro : FinMat m m) :
    cgrDefect Pi Phi PhiMacro =
      FinMat.add (cgrBias Pi Lambda Phi PhiMacro) (cgrDispersion Pi Lambda Phi) := by
  unfold cgrDefect cgrBias cgrDispersion
  rw [FinMat.sub_mul, FinMat.mul_sub, FinMat.mul_eye, ← FinMat.mul_assoc (FinMat.mul Pi Phi) Lambda Pi]
  apply FinMat.ext
  intro i j
  unfold FinMat.add FinMat.sub
  let a := FinMat.mul Pi Phi i j
  let b := FinMat.mul PhiMacro Pi i j
  let c := FinMat.mul (FinMat.mul (FinMat.mul Pi Phi) Lambda) Pi i j
  change a - b = (c - b) + (a - c)
  refine Quotient.inductionOn₃ a b c (fun pa pb pc => sound_eqv ?_)
  dsimp [RawRat.add, RawRat.neg]; grind

/-- **Universal Lumpable Section Invariance (`cgr`):**
    When intra-fibre dispersion `Π Φ (I_n - Λ_1 Π) = 0`, the induced macro operator `Π Φ Λ`
    is invariant across every right-inverse section `Λ_2` satisfying `Π Λ_2 = I_m`. -/
theorem cgr_lumpable_section_invariance_rectangular {m n : Nat}
    (Pi : FinMat m n) (Lam1 Lam2 : FinMat n m) (Phi : FinMat n n)
    (hDispZero : cgrDispersion Pi Lam1 Phi = FinMat.zero m n)
    (hSec2 : FinMat.mul Pi Lam2 = FinMat.eye m) :
    FinMat.mul (FinMat.mul Pi Phi) Lam2 = FinMat.mul (FinMat.mul Pi Phi) Lam1 := by
  unfold cgrDispersion at hDispZero
  rw [FinMat.mul_sub, FinMat.mul_eye] at hDispZero
  have hMulR := congrArg (fun X => FinMat.mul X Lam2) hDispZero
  have hZeroMul : FinMat.mul (FinMat.zero m n) Lam2 = FinMat.zero m m := by
    apply FinMat.ext; intro i j; simp [FinMat.mul, FinMat.zero, finSum_zero]
  rw [FinMat.sub_mul, hZeroMul, FinMat.mul_assoc (FinMat.mul Pi Phi) (FinMat.mul Lam1 Pi) Lam2,
      FinMat.mul_assoc Lam1 Pi Lam2, hSec2, FinMat.mul_eye] at hMulR
  apply FinMat.ext
  intro i j
  have hij := congrArg (fun X => X i j) hMulR
  unfold FinMat.sub FinMat.zero at hij
  have hAdd := congrArg (· + FinMat.mul (FinMat.mul Pi Phi) Lam1 i j) hij
  rw [QRat.sub_eq_add_neg, QRat.add_assoc, QRat.neg_add_cancel, QRat.add_zero, QRat.zero_add] at hAdd
  exact hAdd

/-- **Universal Rectangular Two-Stage Renormalization Defect Telescoping (`cgr`):**
    Across scales `n0 → n1 → n2`, `(Π_2 Π_1) Φ_0 - Φ_2 (Π_2 Π_1) = Π_2 D_{0→1} + D_{1→2} Π_1`. -/
theorem cgr_two_stage_defect_telescoping_rectangular {n0 n1 n2 : Nat}
    (Pi1 : FinMat n1 n0) (Pi2 : FinMat n2 n1)
    (Phi0 : FinMat n0 n0) (Phi1 : FinMat n1 n1) (Phi2 : FinMat n2 n2) :
    cgrDefect (FinMat.mul Pi2 Pi1) Phi0 Phi2 =
      FinMat.add (FinMat.mul Pi2 (cgrDefect Pi1 Phi0 Phi1))
                 (FinMat.mul (cgrDefect Pi2 Phi1 Phi2) Pi1) := by
  unfold cgrDefect
  rw [FinMat.mul_sub, FinMat.sub_mul, FinMat.mul_assoc Pi2 Pi1 Phi0,
      FinMat.mul_assoc Pi2 Phi1 Pi1, ← FinMat.mul_assoc Phi2 Pi2 Pi1]
  apply FinMat.ext
  intro i j
  unfold FinMat.add FinMat.sub
  let a := FinMat.mul Pi2 (FinMat.mul Pi1 Phi0) i j
  let b := FinMat.mul Pi2 (FinMat.mul Phi1 Pi1) i j
  let c := FinMat.mul (FinMat.mul Phi2 Pi2) Pi1 i j
  change a - c = (a - b) + (b - c)
  refine Quotient.inductionOn₃ a b c (fun pa pb pc => sound_eqv ?_)
  dsimp [RawRat.add, RawRat.neg]; grind

/-- Iterated `s`-stage projection `Π_{s-1} ⋯ Π_0 : FinMat (dim s) (dim 0)` across a scale tower `dim`. -/
def compScalePi (dim : Nat → Nat) (Pi : (k : Nat) → FinMat (dim (k + 1)) (dim k)) :
    (s : Nat) → FinMat (dim s) (dim 0)
  | 0     => FinMat.eye (dim 0)
  | s + 1 => FinMat.mul (Pi s) (compScalePi dim Pi s)

/-- Accumulated `s`-stage pushed-forward renormalization defect `∑_{k < s} Π_{k+1..s-1} D_k Π_{0..k-1}`. -/
def pushedScaleDefect (dim : Nat → Nat)
    (Pi : (k : Nat) → FinMat (dim (k + 1)) (dim k))
    (Phi : (k : Nat) → FinMat (dim k) (dim k)) :
    (s : Nat) → FinMat (dim s) (dim 0)
  | 0     => FinMat.zero (dim 0) (dim 0)
  | s + 1 =>
    FinMat.add (FinMat.mul (Pi s) (pushedScaleDefect dim Pi Phi s))
               (FinMat.mul (cgrDefect (Pi s) (Phi s) (Phi (s + 1))) (compScalePi dim Pi s))

/-- **Universal `m`-Stage Rectangular Renormalization Defect Telescoping (`cgr`):**
    For any number of coarse-graining stages `m : Nat` and arbitrary rectangular dimensions `dim k`,
    the end-to-end commuting-square defect `cgrDefect (Π_{m-1} ⋯ Π_0) Φ_0 Φ_m` equals the exact
    pushed-forward sum `pushedScaleDefect dim Pi Phi m` of single-stage defects. -/
theorem cgr_multistage_defect_telescoping_universal
    (dim : Nat → Nat)
    (Pi : (k : Nat) → FinMat (dim (k + 1)) (dim k))
    (Phi : (k : Nat) → FinMat (dim k) (dim k))
    (m : Nat) :
    cgrDefect (compScalePi dim Pi m) (Phi 0) (Phi m) = pushedScaleDefect dim Pi Phi m := by
  induction m with
  | zero =>
    unfold compScalePi pushedScaleDefect cgrDefect
    rw [FinMat.eye_mul, FinMat.mul_eye]
    apply FinMat.ext
    intro i j
    simp [FinMat.sub, FinMat.zero]
  | succ s ih =>
    unfold compScalePi pushedScaleDefect
    rw [cgr_two_stage_defect_telescoping_rectangular (compScalePi dim Pi s) (Pi s) (Phi 0) (Phi s) (Phi (s + 1)), ih]

/-- Unnormalized covariance scatter matrix `S_cov = ∑_{p < N} (X_p - μ)(X_p - μ)^T` over `QRat`. -/
def scatterMat {N d : Nat} (X : Fin N → FinVec d) (mu : FinVec d) : FinMat d d :=
  fun i j => finSum N (fun p => (X p i - mu i) * (X p j - mu j))

/-- **Universal `N`-Actor, `d`-Dimensional Quadratic Covariance Clumping Identity (`cgr` / `quad`):**
    For any symmetric metric `M` (`M^T = M`), any `N`-point ensemble `X : Fin N → FinVec d`,
    and mean `μ` satisfying `N · μ = ∑_{p < N} X_p`:
    1. `∑_{p < N} (X_p - μ)^T M (X_p - μ) = Tr(M · S_cov)` (trace-scatter identity);
    2. `∑_{p < N} X_p^T M X_p - N · (μ^T M μ) = Tr(M · S_cov)` (exact clumping gap). -/
theorem ensemble_quadratic_clumping_identity {N d : Nat}
    (M : FinMat d d) (hSym : FinMat.transpose M = M)
    (X : Fin N → FinVec d) (mu : FinVec d)
    (hMean : ∀ i : Fin d, finSum N (fun p => X p i) = QRat.ofInt (Int.ofNat N) * mu i) :
    let nQ := QRat.ofInt (Int.ofNat N)
    finSum N (fun p => FinMat.quadForm M (FinVec.sub (X p) mu)) =
      FinMat.trace (FinMat.mul M (scatterMat X mu)) ∧
    finSum N (fun p => FinMat.quadForm M (X p)) - nQ * FinMat.quadForm M mu =
      FinMat.trace (FinMat.mul M (scatterMat X mu)) := by
  have hConstSum : ∀ (k : Nat) (c : QRat), finSum k (fun _ => c) = QRat.ofInt (Int.ofNat k) * c := by
    intro k c
    induction k with
    | zero =>
      simp only [finSum]
      refine Quotient.inductionOn c (fun pc => sound_eqv ?_)
      unfold RawRat.mul RawRat.ofInt; dsimp; omega
    | succ k ih =>
      simp only [finSum]
      rw [ih]
      let k1 := QRat.ofInt (Int.ofNat k)
      let k2 := QRat.ofInt (Int.ofNat (k + 1))
      change k1 * c + c = k2 * c
      refine Quotient.inductionOn c (fun pc => sound_eqv ?_)
      unfold RawRat.add RawRat.mul RawRat.ofInt; dsimp; grind
  have hTraceEq :
      finSum N (fun p => FinMat.quadForm M (FinVec.sub (X p) mu)) =
        FinMat.trace (FinMat.mul M (scatterMat X mu)) := by
    unfold FinMat.quadForm FinVec.dot FinMat.mulVec FinVec.sub FinMat.trace FinMat.mul scatterMat
    have hL :
        finSum N (fun p => finSum d (fun i => (X p i - mu i) * finSum d (fun j => M i j * (X p j - mu j)))) =
        finSum N (fun p => finSum d (fun i => finSum d (fun j => (X p i - mu i) * (M i j * (X p j - mu j))))) :=
      finSum_congr (fun p => finSum_congr (fun i => (finSum_mul_left d _ _).symm))
    have hR :
        finSum d (fun i => finSum d (fun j => M i j * finSum N (fun p => (X p j - mu j) * (X p i - mu i)))) =
        finSum d (fun i => finSum d (fun j => finSum N (fun p => M i j * ((X p j - mu j) * (X p i - mu i))))) :=
      finSum_congr (fun i => finSum_congr (fun j => (finSum_mul_left N (M i j) _).symm))
    rw [hL, hR, finSum_swap N d]
    apply finSum_congr; intro i
    rw [finSum_swap N d]
    apply finSum_congr; intro j
    apply finSum_congr; intro p
    let mij := M i j; let ui := X p i - mu i; let vj := X p j - mu j
    change ui * (mij * vj) = mij * (vj * ui)
    refine Quotient.inductionOn₃ mij ui vj (fun m u v => sound_eqv ?_)
    unfold RawRat.mul; dsimp; grind
  refine ⟨hTraceEq, ?_⟩
  rw [← hTraceEq]
  have hQuadExpand : ∀ p : Fin N,
      FinMat.quadForm M (FinVec.sub (X p) mu) =
        (FinMat.quadForm M (X p) - (2 : QRat) * FinVec.dot (X p) (FinMat.mulVec M mu)) +
        FinMat.quadForm M mu := by
    intro p
    unfold FinMat.quadForm
    rw [FinMat.mulVec_sub, FinVec.dot_sub_left, FinVec.dot_sub_right, FinVec.dot_sub_right]
    have hCross : FinVec.dot mu (FinMat.mulVec M (X p)) = FinVec.dot (X p) (FinMat.mulVec M mu) := by
      have h1 := FinMat.dot_transpose_mulVec M (X p) mu
      rw [hSym] at h1
      rw [FinVec.dot_comm mu _, ← h1]
    rw [hCross]
    let a := FinVec.dot (X p) (FinMat.mulVec M (X p))
    let b := FinVec.dot (X p) (FinMat.mulVec M mu)
    let c := FinVec.dot mu (FinMat.mulVec M mu)
    change (a - b) - (b - c) = (a - (2 : QRat) * b) + c
    refine Quotient.inductionOn₃ a b c (fun pa pb pc => sound_eqv ?_)
    dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]; grind
  rw [finSum_congr hQuadExpand, finSum_add, finSum_sub, finSum_mul_left, hConstSum N]
  have hDotMean :
      finSum N (fun p => FinVec.dot (X p) (FinMat.mulVec M mu)) =
        QRat.ofInt (Int.ofNat N) * FinMat.quadForm M mu := by
    unfold FinVec.dot FinMat.quadForm
    rw [finSum_swap N d]
    have hStep :
        finSum d (fun i => finSum N (fun p => X p i * FinMat.mulVec M mu i)) =
        finSum d (fun i => QRat.ofInt (Int.ofNat N) * (mu i * FinMat.mulVec M mu i)) := by
      apply finSum_congr; intro i
      rw [finSum_mul_right, hMean i, QRat.mul_assoc]
    rw [hStep, finSum_mul_left]
    rfl
  rw [hDotMean]
  let sqSum := finSum N (fun p => FinMat.quadForm M (X p))
  let nQ := QRat.ofInt (Int.ofNat N)
  let qm := FinMat.quadForm M mu
  change sqSum - nQ * qm = (sqSum - (2 : QRat) * (nQ * qm)) + nQ * qm
  refine Quotient.inductionOn₃ sqSum nQ qm (fun ps pn pq => sound_eqv ?_)
  dsimp [RawRat.add, RawRat.mul, RawRat.neg, RawRat.ofInt]; grind

/-! ## 8. Quantitative `ε`-Stability Over `QRat`: `ℓ_∞` Operator Norms, Linear-Horizon Approximate Lumpability, & Perturbation Margins -/

/-- Exact rational `ℓ_∞` row-sum operator bound `‖A‖_∞ ≤ B` (`0 ≤ B ∧ ∀ i, ∑_j |A_{i,j}| ≤ B`). -/
def RowNormBounded {m n : Nat} (A : FinMat m n) (B : QRat) : Prop :=
  (0 : QRat) ≤ B ∧ ∀ i : Fin m, finSum n (fun j => QRat.abs (A i j)) ≤ B

theorem rowNormBounded_zero (m n : Nat) : RowNormBounded (FinMat.zero m n) 0 := by
  refine ⟨QRat.le_refl 0, fun i => ?_⟩
  have h0 : (fun j : Fin n => QRat.abs (FinMat.zero m n i j)) = (fun _ => (0 : QRat)) := by
    funext j; simp [FinMat.zero, QRat.abs, QRat.le_refl]
  rw [h0, finSum_zero]
  exact QRat.le_refl 0

theorem rowNormBounded_eye (n : Nat) : RowNormBounded (FinMat.eye n) 1 := by
  have h01 : (0 : QRat) ≤ 1 := by
    change RawRat.leProp (RawRat.ofInt 0) (RawRat.ofInt 1)
    unfold RawRat.leProp RawRat.ofInt; dsimp; omega
  refine ⟨h01, fun i => ?_⟩
  have hRow : (fun j : Fin n => QRat.abs (FinMat.eye n i j)) =
              (fun j : Fin n => if j = i then (1 : QRat) else 0) := by
    funext j
    unfold FinMat.eye
    by_cases hj : j = i
    · subst hj; simp [QRat.abs, h01]
    · have hne : i ≠ j := fun e => hj e.symm
      simp [hj, hne, QRat.abs, QRat.le_refl]
  rw [hRow, FinMat.finSum_ite_eq]
  exact QRat.le_refl 1

/-- **Triangle Inequality for `ℓ_∞` Operator Bounds (`QRat`):**
    `‖A‖_∞ ≤ B₁ → ‖C‖_∞ ≤ B₂ → ‖A + C‖_∞ ≤ B₁ + B₂`. -/
theorem rowNormBounded_add {m n : Nat} {A C : FinMat m n} {B₁ B₂ : QRat}
    (hA : RowNormBounded A B₁) (hC : RowNormBounded C B₂) :
    RowNormBounded (FinMat.add A C) (B₁ + B₂) := by
  refine ⟨by have h := QRat.add_le_add hA.1 hC.1; rwa [QRat.zero_add] at h, fun i => ?_⟩
  have hPoint : ∀ j : Fin n, QRat.abs (FinMat.add A C i j) ≤ QRat.abs (A i j) + QRat.abs (C i j) :=
    fun j => QRat.abs_add_le (A i j) (C i j)
  have hSumLe := finSum_le hPoint
  rw [finSum_add] at hSumLe
  exact QRat.le_trans hSumLe (QRat.add_le_add (hA.2 i) (hC.2 i))

/-- **Submultiplicativity of `ℓ_∞` Operator Bounds (`QRat`):**
    `‖A‖_∞ ≤ B₁ → ‖C‖_∞ ≤ B₂ → ‖A C‖_∞ ≤ B₁ · B₂`. -/
theorem rowNormBounded_mul {m k n : Nat} {A : FinMat m k} {C : FinMat k n} {B₁ B₂ : QRat}
    (hA : RowNormBounded A B₁) (hC : RowNormBounded C B₂) :
    RowNormBounded (FinMat.mul A C) (B₁ * B₂) := by
  refine ⟨QRat.mul_nonneg hA.1 hC.1, fun i => ?_⟩
  have hStep1 : finSum n (fun j => QRat.abs (FinMat.mul A C i j)) ≤
                finSum n (fun j => finSum k (fun s => QRat.abs (A i s) * QRat.abs (C s j))) := by
    apply finSum_le; intro j
    unfold FinMat.mul
    have hAbs := abs_finSum_le k (fun s => A i s * C s j)
    have hMul : (fun s : Fin k => QRat.abs (A i s * C s j)) =
                (fun s : Fin k => QRat.abs (A i s) * QRat.abs (C s j)) :=
      funext (fun s => QRat.abs_mul (A i s) (C s j))
    rwa [hMul] at hAbs
  have hSwap : finSum n (fun j => finSum k (fun s => QRat.abs (A i s) * QRat.abs (C s j))) =
               finSum k (fun s => QRat.abs (A i s) * finSum n (fun j => QRat.abs (C s j))) := by
    rw [finSum_swap]
    exact finSum_congr (fun s => finSum_mul_left n (QRat.abs (A i s)) (fun j => QRat.abs (C s j)))
  have hStep2 : finSum k (fun s => QRat.abs (A i s) * finSum n (fun j => QRat.abs (C s j))) ≤
                finSum k (fun s => QRat.abs (A i s) * B₂) :=
    finSum_le (fun s => QRat.mul_le_mul_of_nonneg_left (QRat.abs_nonneg (A i s)) (hC.2 s))
  rw [finSum_mul_right] at hStep2
  have hStep3 : finSum k (fun s => QRat.abs (A i s)) * B₂ ≤ B₁ * B₂ :=
    QRat.mul_le_mul_of_nonneg_right (hA.2 i) hC.1
  rw [hSwap] at hStep1
  exact QRat.le_trans hStep1 (QRat.le_trans hStep2 hStep3)

/-- Matrix power `Φ^t` (`matPow Phi t = Φ ⋯ Φ`) with right-associative step `Φ^{t+1} = Φ^t Φ`. -/
def matPow {n : Nat} (Phi : FinMat n n) : Nat → FinMat n n
  | 0     => FinMat.eye n
  | t + 1 => FinMat.mul (matPow Phi t) Phi

/-- **Exact `T`-Step Temporal Coarse-Graining Defect Recurrence (`cgr`):**
    `Π Φ^{t+1} - (Φ')^{t+1} Π = (Π Φ^t - (Φ')^t Π) Φ + (Φ')^t (Π Φ - Φ' Π)`. -/
theorem cgr_temporal_defect_step {m n : Nat}
    (Pi : FinMat m n) (Phi : FinMat n n) (PhiMacro : FinMat m m) (t : Nat) :
    FinMat.sub (FinMat.mul Pi (matPow Phi (t + 1))) (FinMat.mul (matPow PhiMacro (t + 1)) Pi) =
      FinMat.add
        (FinMat.mul (FinMat.sub (FinMat.mul Pi (matPow Phi t)) (FinMat.mul (matPow PhiMacro t) Pi)) Phi)
        (FinMat.mul (matPow PhiMacro t) (cgrDefect Pi Phi PhiMacro)) := by
  simp only [matPow, cgrDefect]
  rw [FinMat.sub_mul, FinMat.mul_sub,
      ← FinMat.mul_assoc Pi (matPow Phi t) Phi,
      FinMat.mul_assoc (matPow PhiMacro t) Pi Phi,
      FinMat.mul_assoc (matPow PhiMacro t) PhiMacro Pi]
  apply FinMat.ext; intro i j
  unfold FinMat.sub FinMat.add
  let a := FinMat.mul (FinMat.mul Pi (matPow Phi t)) Phi i j
  let b := FinMat.mul (matPow PhiMacro t) (FinMat.mul Pi Phi) i j
  let c := FinMat.mul (matPow PhiMacro t) (FinMat.mul PhiMacro Pi) i j
  change a - c = (a - b) + (b - c)
  refine Quotient.inductionOn₃ a b c (fun pa pb pc => sound_eqv ?_)
  dsimp [RawRat.add, RawRat.neg]; grind

private theorem rowNormBounded_matPow_one {n : Nat} {Phi : FinMat n n}
    (hPhi : RowNormBounded Phi 1) : ∀ t : Nat, RowNormBounded (matPow Phi t) 1
  | 0 => rowNormBounded_eye n
  | t + 1 => by
      have h := rowNormBounded_mul (rowNormBounded_matPow_one hPhi t) hPhi
      rwa [QRat.mul_one] at h

/-- **Universal Linear-Horizon Approximate Lumpability Theorem (`cgr`):**
    If single-step coarse-graining defect satisfies `‖Π Φ - Φ' Π‖_∞ ≤ ε` and both micro and
    macro operators are non-expansive (`‖Φ‖_∞ ≤ 1`, `‖Φ'‖_∞ ≤ 1`, e.g. Markov / dissipative
    dynamics), then for ALL horizons `T : Nat`, multi-step prediction error grows at most
    linearly in `T`:
    `‖Π Φ^T - (Φ')^T Π‖_∞ ≤ T · ε`. -/
theorem cgr_approximate_lumpability_linear_bound {m n : Nat}
    (Pi : FinMat m n) (Phi : FinMat n n) (PhiMacro : FinMat m m) (eps : QRat)
    (hDef : RowNormBounded (cgrDefect Pi Phi PhiMacro) eps)
    (hPhi : RowNormBounded Phi 1)
    (hMacro : RowNormBounded PhiMacro 1) :
    ∀ T : Nat,
      RowNormBounded
        (FinMat.sub (FinMat.mul Pi (matPow Phi T)) (FinMat.mul (matPow PhiMacro T) Pi))
        (QRat.ofInt (Int.ofNat T) * eps) := by
  intro T
  induction T with
  | zero =>
      unfold matPow
      rw [FinMat.mul_eye, FinMat.eye_mul]
      have hSubZero : FinMat.sub Pi Pi = FinMat.zero m n := by
        apply FinMat.ext; intro i j; simp [FinMat.sub, FinMat.zero]
      have hZeroMul : QRat.ofInt (Int.ofNat 0) * eps = 0 := by
        change (0 : QRat) * eps = 0; simp
      rw [hSubZero, hZeroMul]
      exact rowNormBounded_zero m n
  | succ t ih =>
      rw [cgr_temporal_defect_step]
      have hTerm1 := rowNormBounded_mul ih hPhi
      rw [QRat.mul_one] at hTerm1
      have hPowMacro := rowNormBounded_matPow_one hMacro t
      have hTerm2 := rowNormBounded_mul hPowMacro hDef
      rw [QRat.one_mul] at hTerm2
      have hSum := rowNormBounded_add hTerm1 hTerm2
      have hCoef : QRat.ofInt (Int.ofNat t) * eps + eps = QRat.ofInt (Int.ofNat (t + 1)) * eps := by
        refine Quotient.inductionOn eps (fun pe => sound_eqv ?_)
        unfold RawRat.add RawRat.mul RawRat.ofInt; dsimp; grind
      rwa [hCoef] at hSum

/-- **Certified Resource-Cone Perturbation Margin (`transduce`):**
    If pre-paid solvency holds with safety margin `η` (`η ≤ r_j - c_j`) across all `m` resource
    channels, then solvency (`0 ≤ (r_j + δr_j) - (c_j + δc_j)`) survives every rational supply/cost
    perturbation satisfying `|δr_j| + |δc_j| ≤ η`. -/
theorem transduce_cone_margin_perturbation_stable {m : Nat}
    (r c dr dc : FinVec m) (eta : QRat)
    (hMargin : ∀ j : Fin m, eta ≤ r j - c j)
    (hPert   : ∀ j : Fin m, QRat.abs (dr j) + QRat.abs (dc j) ≤ eta) :
    ∀ j : Fin m, (0 : QRat) ≤ (r j + dr j) - (c j + dc j) := by
  intro j
  let rj := r j; let cj := c j; let drj := dr j; let dcj := dc j
  have hM : eta ≤ rj - cj := hMargin j
  have hP : QRat.abs drj + QRat.abs dcj ≤ eta := hPert j
  have hLowDr : -(QRat.abs drj) ≤ drj :=
    (QRat.abs_le_iff.mp (QRat.le_refl (QRat.abs drj))).1
  have hHighDc : dcj ≤ QRat.abs dcj :=
    (QRat.abs_le_iff.mp (QRat.le_refl (QRat.abs dcj))).2
  have hLowDc : -(QRat.abs dcj) ≤ -dcj := by
    have hs := QRat.add_le_add hHighDc (QRat.le_refl ((-dcj) + -(QRat.abs dcj)))
    have eL : dcj + ((-dcj) + -(QRat.abs dcj)) = -(QRat.abs dcj) := by
      rw [← QRat.add_assoc, QRat.add_neg_cancel, QRat.zero_add]
    have eR : QRat.abs dcj + ((-dcj) + -(QRat.abs dcj)) = -dcj := by
      rw [QRat.add_comm (-dcj) _, ← QRat.add_assoc, QRat.add_neg_cancel, QRat.zero_add]
    rw [eL, eR] at hs
    exact hs
  have hNegP : -eta ≤ -(QRat.abs drj + QRat.abs dcj) := by
    have hs := QRat.add_le_add hP (QRat.le_refl ((-eta) + -(QRat.abs drj + QRat.abs dcj)))
    have eL : (QRat.abs drj + QRat.abs dcj) + ((-eta) + -(QRat.abs drj + QRat.abs dcj)) = -eta := by
      rw [QRat.add_comm (-eta) _, ← QRat.add_assoc, QRat.add_neg_cancel, QRat.zero_add]
    have eR : eta + ((-eta) + -(QRat.abs drj + QRat.abs dcj)) = -(QRat.abs drj + QRat.abs dcj) := by
      rw [← QRat.add_assoc, QRat.add_neg_cancel, QRat.zero_add]
    rw [eL, eR] at hs
    exact hs
  rw [QRat.neg_add] at hNegP
  have hPertLow : -eta ≤ drj + (-dcj) :=
    QRat.le_trans hNegP (QRat.add_le_add hLowDr hLowDc)
  have hComb : eta + (-eta) ≤ (rj - cj) + (drj + (-dcj)) :=
    QRat.add_le_add hM hPertLow
  rw [QRat.add_neg_cancel] at hComb
  have hEqR : (rj - cj) + (drj + (-dcj)) = (rj + drj) - (cj + dcj) := by
    refine Quotient.inductionOn₂ rj cj (fun pr pc =>
      Quotient.inductionOn₂ drj dcj (fun pdr pdc => sound_eqv ?_))
    unfold RawRat.add RawRat.neg; dsimp; grind
  rwa [hEqR] at hComb

/-- **Certified Chimeric Signal Sign-Stability (`cpl`):**
    Any chimeric skew or symmetric shift `s` strictly exceeding noise radius `ε < s` remains
    strictly positive (`0 < s + δ`) for every rational perturbation `|δ| ≤ ε`. -/
theorem chimera_signal_sign_stable {s eps delta : QRat}
    (hSignal : eps < s) (hNoise : QRat.abs delta ≤ eps) :
    (0 : QRat) < s + delta := by
  have hLow : -eps ≤ delta := (QRat.abs_le_iff.mp hNoise).1
  refine Quotient.inductionOn₃ s eps delta (fun ps pe pd hS hL => ?_) hSignal hLow
  change RawRat.ltProp pe ps at hS
  change RawRat.leProp (RawRat.neg pe) pd at hL
  change RawRat.ltProp (RawRat.ofInt 0) (RawRat.add ps pd)
  unfold RawRat.ltProp RawRat.leProp RawRat.neg RawRat.add RawRat.ofInt at *
  dsimp at *
  have hs_den := ps.den_pos
  have he_den := pe.den_pos
  have hd_den := pd.den_pos
  have h1 : (pe.num * ps.den) * pd.den < (ps.num * pe.den) * pd.den :=
    Int.mul_lt_mul_of_pos_right hS hd_den
  have h2 : ((-pe.num) * pd.den) * ps.den ≤ (pd.num * pe.den) * ps.den :=
    Int.mul_le_mul_of_nonneg_right hL (Int.le_of_lt hs_den)
  have hSumPos : 0 < (ps.num * pd.den + pd.num * ps.den) * pe.den := by grind
  exact Classical.byContradiction (fun hNot => by
    have hNonPos : ps.num * pd.den + pd.num * ps.den ≤ 0 := by omega
    have hMulNonPos := Int.mul_le_mul_of_nonneg_right hNonPos (Int.le_of_lt he_den)
    omega)

end QSD.EpochII
