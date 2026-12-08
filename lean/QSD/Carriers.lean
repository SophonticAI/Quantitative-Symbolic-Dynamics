/-
Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
Licensed under CC-BY-4.0 (no patent license granted); see ../../LICENSE.

Quantitative Symbolic Dynamics (QSD) — Typed Algebraic Carriers & Exact Rationals (`QRat`).
Self-contained, zero-external-dependency carrier definitions over Lean 4 core (`Init`),
providing exact rationals `QRat`, general `n`-dimensional rational vectors `FinVec n`,
rectangular `m × n` rational matrices `FinMat m n`, and discrete deductive/support carriers
for all 21 canonical QSD operators.
-/

namespace QSD

/-- Closed enumeration of the 21 canonical QSD operators (14 Epoch-I + 7 Epoch-II). -/
inductive Operator where
  | Cl | neg | inv | nf | pi | matchOp | compare | disj | sat
  | addr | pol | sup | existsOp | rho
  | cpl | comm | transduce | flux | quad | saddle | cgr
  deriving DecidableEq, Repr

/-- Polarity flag on an atom (`pos` or `neg`). -/
inductive Polarity where
  | pos
  | neg
  deriving DecidableEq, Repr

/-- Typed atom `predicate(args) ± polarity` over entity type `E` and predicate type `P`. -/
structure Atom (P : Type) (E : Type) where
  pred : P
  args : List E
  pol  : Polarity
  deriving DecidableEq, Repr

/-- Binary relation over entity domain `α`. -/
abbrev Rel (α : Type) := α → α → Prop

/-- Three-valued defeasible argumentation support state (`sup`). -/
inductive SupportState where
  | supported
  | undermined
  | undecided
  deriving DecidableEq, Repr

/-- Output policy surface labels (`pol`). -/
inductive PolicyLabel where
  | trueLabel
  | falseLabel
  | unknownLabel
  deriving DecidableEq, Repr

/-- Policy partition mode (`closedBinary` vs `openTernary`). -/
inductive PolicyMode where
  | closedBinary
  | openTernary
  deriving DecidableEq, Repr

/-! ## Self-Contained Exact Rational Carrier `QRat` -/

/-- Unreduced rational representation `(num, den)` with strictly positive integer denominator `0 < den`. -/
structure RawRat where
  num     : Int
  den     : Int
  den_pos : 0 < den
  deriving Repr

namespace RawRat

theorem den_ne_zero (q : RawRat) : q.den ≠ 0 := by
  have h := q.den_pos
  omega

/-- Cross-multiplication equivalence `p.num * q.den = q.num * p.den`. -/
def Eqv (p q : RawRat) : Prop :=
  p.num * q.den = q.num * p.den

instance decidableEqv (p q : RawRat) : Decidable (Eqv p q) :=
  inferInstanceAs (Decidable (p.num * q.den = q.num * p.den))

theorem eqv_refl (p : RawRat) : Eqv p p := rfl

theorem eqv_symm {p q : RawRat} (h : Eqv p q) : Eqv q p := h.symm

theorem eqv_trans {p q r : RawRat} (hpq : Eqv p q) (hqr : Eqv q r) : Eqv p r := by
  unfold Eqv at *
  have hq : q.den ≠ 0 := q.den_ne_zero
  have hmul : (p.num * r.den) * q.den = (r.num * p.den) * q.den := by
    calc
      (p.num * r.den) * q.den = (p.num * q.den) * r.den := by grind
      _ = (q.num * p.den) * r.den := by rw [hpq]
      _ = (q.num * r.den) * p.den := by grind
      _ = (r.num * q.den) * p.den := by rw [hqr]
      _ = (r.num * p.den) * q.den := by grind
  exact Int.eq_of_mul_eq_mul_right hq hmul

instance instSetoid : Setoid RawRat where
  r := Eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def ofInt (z : Int) : RawRat := ⟨z, 1, by omega⟩

def add (p q : RawRat) : RawRat :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, Int.mul_pos p.den_pos q.den_pos⟩

def neg (p : RawRat) : RawRat :=
  ⟨-p.num, p.den, p.den_pos⟩

def sub (p q : RawRat) : RawRat :=
  add p (neg q)

def mul (p q : RawRat) : RawRat :=
  ⟨p.num * q.num, p.den * q.den, Int.mul_pos p.den_pos q.den_pos⟩

def leProp (p q : RawRat) : Prop :=
  p.num * q.den ≤ q.num * p.den

def ltProp (p q : RawRat) : Prop :=
  p.num * q.den < q.num * p.den

theorem add_well_def {p₁ p₂ q₁ q₂ : RawRat} (hp : Eqv p₁ p₂) (hq : Eqv q₁ q₂) :
    Eqv (add p₁ q₁) (add p₂ q₂) := by
  unfold Eqv add at *
  grind

theorem neg_well_def {p₁ p₂ : RawRat} (hp : Eqv p₁ p₂) :
    Eqv (neg p₁) (neg p₂) := by
  unfold Eqv neg at *
  grind

theorem mul_well_def {p₁ p₂ q₁ q₂ : RawRat} (hp : Eqv p₁ p₂) (hq : Eqv q₁ q₂) :
    Eqv (mul p₁ q₁) (mul p₂ q₂) := by
  unfold Eqv mul at *
  grind

theorem le_well_def {p₁ p₂ q₁ q₂ : RawRat} (hp : Eqv p₁ p₂) (hq : Eqv q₁ q₂) :
    leProp p₁ q₁ ↔ leProp p₂ q₂ := by
  unfold leProp Eqv at *
  have hp1 := p₁.den_pos
  have hp2 := p₂.den_pos
  have hq1 := q₁.den_pos
  have hq2 := q₂.den_pos
  constructor
  · intro h
    have h1 : (p₁.num * q₁.den) * (p₂.den * q₂.den) ≤
              (q₁.num * p₁.den) * (p₂.den * q₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (Int.le_of_lt hp2) (Int.le_of_lt hq2))
    have h2 : (p₂.num * q₂.den) * (p₁.den * q₁.den) ≤
              (q₂.num * p₂.den) * (p₁.den * q₁.den) := by
      have heqL : (p₁.num * q₁.den) * (p₂.den * q₂.den) =
                  (p₂.num * q₂.den) * (p₁.den * q₁.den) := by grind
      have heqR : (q₁.num * p₁.den) * (p₂.den * q₂.den) =
                  (q₂.num * p₂.den) * (p₁.den * q₁.den) := by grind
      omega
    exact Int.le_of_mul_le_mul_right h2 (Int.mul_pos hp1 hq1)
  · intro h
    have h1 : (p₂.num * q₂.den) * (p₁.den * q₁.den) ≤
              (q₂.num * p₂.den) * (p₁.den * q₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (Int.le_of_lt hp1) (Int.le_of_lt hq1))
    have h2 : (p₁.num * q₁.den) * (p₂.den * q₂.den) ≤
              (q₁.num * p₁.den) * (p₂.den * q₂.den) := by
      have heqL : (p₂.num * q₂.den) * (p₁.den * q₁.den) =
                  (p₁.num * q₁.den) * (p₂.den * q₂.den) := by grind
      have heqR : (q₂.num * p₂.den) * (p₁.den * q₁.den) =
                  (q₁.num * p₁.den) * (p₂.den * q₂.den) := by grind
      omega
    exact Int.le_of_mul_le_mul_right h2 (Int.mul_pos hp2 hq2)

theorem lt_well_def {p₁ p₂ q₁ q₂ : RawRat} (hp : Eqv p₁ p₂) (hq : Eqv q₁ q₂) :
    ltProp p₁ q₁ ↔ ltProp p₂ q₂ := by
  have hswap := le_well_def hq hp
  unfold ltProp
  unfold leProp at hswap
  omega

end RawRat

/-- Exact rational number carrier `ℚ` constructed as `Quotient RawRat.instSetoid`. -/
def QRat : Type := Quotient RawRat.instSetoid

namespace QRat

def mkRaw (r : RawRat) : QRat := Quotient.mk RawRat.instSetoid r

/-- Construct exact rational `num / den` given `0 < den`. -/
def mk (num : Int) (den : Int) (h : 0 < den := by omega) : QRat :=
  mkRaw ⟨num, den, h⟩

def ofInt (z : Int) : QRat := mkRaw (RawRat.ofInt z)

def zero : QRat := ofInt 0
def one  : QRat := ofInt 1
def half : QRat := mk 1 2

instance : Zero QRat := ⟨zero⟩
instance : One QRat := ⟨one⟩
instance (n : Nat) : OfNat QRat n := ⟨ofInt (Int.ofNat n)⟩
instance : Coe Int QRat := ⟨ofInt⟩

instance : DecidableEq QRat :=
  fun a b =>
    Quotient.recOnSubsingleton₂ a b (fun p q =>
      if h : RawRat.Eqv p q then isTrue (Quotient.sound h)
      else isFalse (fun heq => h (Quotient.exact heq)))

def add (a b : QRat) : QRat :=
  Quotient.lift₂ (fun p q => mkRaw (RawRat.add p q))
    (fun _ _ _ _ hp hq => Quotient.sound (RawRat.add_well_def hp hq)) a b

def neg (a : QRat) : QRat :=
  Quotient.lift (fun p => mkRaw (RawRat.neg p))
    (fun _ _ hp => Quotient.sound (RawRat.neg_well_def hp)) a

def sub (a b : QRat) : QRat := add a (neg b)

def mul (a b : QRat) : QRat :=
  Quotient.lift₂ (fun p q => mkRaw (RawRat.mul p q))
    (fun _ _ _ _ hp hq => Quotient.sound (RawRat.mul_well_def hp hq)) a b

def le (a b : QRat) : Prop :=
  Quotient.lift₂ RawRat.leProp (fun _ _ _ _ hp hq => propext (RawRat.le_well_def hp hq)) a b

def lt (a b : QRat) : Prop :=
  Quotient.lift₂ RawRat.ltProp (fun _ _ _ _ hp hq => propext (RawRat.lt_well_def hp hq)) a b

instance : Add QRat := ⟨add⟩
instance : Neg QRat := ⟨neg⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩

instance decidableLE (a b : QRat) : Decidable (a ≤ b) :=
  Quotient.recOnSubsingleton₂ a b (fun p q =>
    inferInstanceAs (Decidable (p.num * q.den ≤ q.num * p.den)))

instance decidableLT (a b : QRat) : Decidable (a < b) :=
  Quotient.recOnSubsingleton₂ a b (fun p q =>
    inferInstanceAs (Decidable (p.num * q.den < q.num * p.den)))

theorem add_comm (a b : QRat) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.add p q) (RawRat.add q p)
  unfold RawRat.Eqv RawRat.add
  grind

theorem add_assoc (a b c : QRat) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.add (RawRat.add p q) r) (RawRat.add p (RawRat.add q r))
  unfold RawRat.Eqv RawRat.add
  grind

@[simp] theorem zero_add (a : QRat) : 0 + a = a := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.add (RawRat.ofInt 0) p) p
  unfold RawRat.Eqv RawRat.add RawRat.ofInt
  grind

@[simp] theorem add_zero (a : QRat) : a + 0 = a := by
  rw [add_comm, zero_add]

@[simp] theorem neg_add_cancel (a : QRat) : (-a) + a = 0 := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.add (RawRat.neg p) p) (RawRat.ofInt 0)
  unfold RawRat.Eqv RawRat.add RawRat.neg RawRat.ofInt
  grind

@[simp] theorem add_neg_cancel (a : QRat) : a + (-a) = 0 := by
  rw [add_comm, neg_add_cancel]

theorem sub_eq_add_neg (a b : QRat) : a - b = a + (-b) := rfl

@[simp] theorem sub_self (a : QRat) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

@[simp] theorem neg_neg (a : QRat) : -(-a) = a := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.neg (RawRat.neg p)) p
  unfold RawRat.Eqv RawRat.neg
  grind

theorem neg_add (a b : QRat) : -(a + b) = (-a) + (-b) := by
  refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.neg (RawRat.add p q)) (RawRat.add (RawRat.neg p) (RawRat.neg q))
  unfold RawRat.Eqv RawRat.neg RawRat.add
  grind

@[simp] theorem neg_zero : -(0 : QRat) = 0 := by
  apply Quotient.sound
  change RawRat.Eqv (RawRat.neg (RawRat.ofInt 0)) (RawRat.ofInt 0)
  unfold RawRat.Eqv RawRat.neg RawRat.ofInt
  dsimp

theorem mul_comm (a b : QRat) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.mul p q) (RawRat.mul q p)
  unfold RawRat.Eqv RawRat.mul
  grind

theorem mul_assoc (a b c : QRat) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.mul (RawRat.mul p q) r) (RawRat.mul p (RawRat.mul q r))
  unfold RawRat.Eqv RawRat.mul
  grind

@[simp] theorem one_mul (a : QRat) : 1 * a = a := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.mul (RawRat.ofInt 1) p) p
  unfold RawRat.Eqv RawRat.mul RawRat.ofInt
  grind

@[simp] theorem mul_one (a : QRat) : a * 1 = a := by
  rw [mul_comm, one_mul]

@[simp] theorem zero_mul (a : QRat) : 0 * a = 0 := by
  refine Quotient.inductionOn a (fun p => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.mul (RawRat.ofInt 0) p) (RawRat.ofInt 0)
  unfold RawRat.Eqv RawRat.mul RawRat.ofInt
  grind

@[simp] theorem mul_zero (a : QRat) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem mul_add (a b c : QRat) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c (fun p q r => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.mul p (RawRat.add q r)) (RawRat.add (RawRat.mul p q) (RawRat.mul p r))
  unfold RawRat.Eqv RawRat.mul RawRat.add
  grind

theorem add_mul (a b c : QRat) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm a c, mul_comm b c]

theorem mul_neg (a b : QRat) : a * (-b) = -(a * b) := by
  refine Quotient.inductionOn₂ a b (fun p q => Quotient.sound ?_)
  change RawRat.Eqv (RawRat.mul p (RawRat.neg q)) (RawRat.neg (RawRat.mul p q))
  unfold RawRat.Eqv RawRat.mul RawRat.neg
  grind

theorem neg_mul (a b : QRat) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : QRat) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : QRat) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem half_add_half : half + half = (1 : QRat) := by
  apply Quotient.sound
  change RawRat.Eqv (RawRat.add ⟨1, 2, _⟩ ⟨1, 2, _⟩) (RawRat.ofInt 1)
  unfold RawRat.Eqv RawRat.add RawRat.ofInt
  dsimp

theorem two_mul_half_eq_one : (2 : QRat) * half = 1 := by
  apply Quotient.sound
  change RawRat.Eqv (RawRat.mul (RawRat.ofInt 2) ⟨1, 2, _⟩) (RawRat.ofInt 1)
  unfold RawRat.Eqv RawRat.mul RawRat.ofInt
  dsimp

theorem two_mul_half (a : QRat) : (2 : QRat) * (half * a) = a := by
  rw [← mul_assoc, two_mul_half_eq_one, one_mul]

theorem le_refl (a : QRat) : a ≤ a := by
  refine Quotient.inductionOn a (fun p => ?_)
  change p.num * p.den ≤ p.num * p.den
  omega

theorem le_trans {a b c : QRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun p q r hpq hqr => ?_) hab hbc
  change RawRat.leProp p q at hpq
  change RawRat.leProp q r at hqr
  change RawRat.leProp p r
  unfold RawRat.leProp at *
  have hq := q.den_pos
  have hr := r.den_pos
  have hp := p.den_pos
  have h1 : (p.num * q.den) * r.den ≤ (q.num * p.den) * r.den :=
    Int.mul_le_mul_of_nonneg_right hpq (Int.le_of_lt hr)
  have h2 : (q.num * r.den) * p.den ≤ (r.num * q.den) * p.den :=
    Int.mul_le_mul_of_nonneg_right hqr (Int.le_of_lt hp)
  have h3 : (p.num * r.den) * q.den ≤ (r.num * p.den) * q.den := by
    have e1 : (p.num * q.den) * r.den = (p.num * r.den) * q.den := by grind
    have e2 : (q.num * p.den) * r.den = (q.num * r.den) * p.den := by grind
    have e3 : (r.num * q.den) * p.den = (r.num * p.den) * q.den := by grind
    omega
  exact Int.le_of_mul_le_mul_right h3 hq

theorem lt_trans {a b c : QRat} (hab : a < b) (hbc : b < c) : a < c := by
  refine Quotient.inductionOn₃ a b c (fun p q r hpq hqr => ?_) hab hbc
  change RawRat.ltProp p q at hpq
  change RawRat.ltProp q r at hqr
  change RawRat.ltProp p r
  unfold RawRat.ltProp at *
  have hq := q.den_pos
  have hr := r.den_pos
  have hp := p.den_pos
  have h1 : (p.num * q.den) * r.den < (q.num * p.den) * r.den :=
    Int.mul_lt_mul_of_pos_right hpq hr
  have h2 : (q.num * r.den) * p.den < (r.num * q.den) * p.den :=
    Int.mul_lt_mul_of_pos_right hqr hp
  have h3 : (p.num * r.den) * q.den < (r.num * p.den) * q.den := by
    have e1 : (p.num * q.den) * r.den = (p.num * r.den) * q.den := by grind
    have e2 : (q.num * p.den) * r.den = (q.num * r.den) * p.den := by grind
    have e3 : (r.num * q.den) * p.den = (r.num * p.den) * q.den := by grind
    omega
  exact Classical.byContradiction (fun hnot => by
    have hge : r.num * p.den ≤ p.num * r.den := by omega
    have hmulge : (r.num * p.den) * q.den ≤ (p.num * r.den) * q.den :=
      Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hq)
    omega)

theorem le_antisymm {a b : QRat} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun p q hpq hqp => Quotient.sound ?_) hab hba
  change RawRat.leProp p q at hpq
  change RawRat.leProp q p at hqp
  change RawRat.Eqv p q
  unfold RawRat.leProp RawRat.Eqv at *
  omega

theorem le_total (a b : QRat) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b (fun p q => ?_)
  change RawRat.leProp p q ∨ RawRat.leProp q p
  unfold RawRat.leProp
  omega

theorem add_le_add {a b c d : QRat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  refine Quotient.inductionOn₂ a b (fun p q hpq =>
    Quotient.inductionOn₂ c d (fun r s hrs => ?_) hcd) hab
  change RawRat.leProp p q at hpq
  change RawRat.leProp r s at hrs
  change RawRat.leProp (RawRat.add p r) (RawRat.add q s)
  unfold RawRat.leProp RawRat.add at *
  have hp := p.den_pos
  have hq := q.den_pos
  have hr := r.den_pos
  have hs := s.den_pos
  have h1 : (p.num * q.den) * (r.den * s.den) ≤
            (q.num * p.den) * (r.den * s.den) :=
    Int.mul_le_mul_of_nonneg_right hpq (Int.mul_nonneg (Int.le_of_lt hr) (Int.le_of_lt hs))
  have h2 : (r.num * s.den) * (p.den * q.den) ≤
            (s.num * r.den) * (p.den * q.den) :=
    Int.mul_le_mul_of_nonneg_right hrs (Int.mul_nonneg (Int.le_of_lt hp) (Int.le_of_lt hq))
  grind

theorem add_lt_add {a b c d : QRat} (hab : a < b) (hcd : c < d) : a + c < b + d := by
  refine Quotient.inductionOn₂ a b (fun p q hpq =>
    Quotient.inductionOn₂ c d (fun r s hrs => ?_) hcd) hab
  change RawRat.ltProp p q at hpq
  change RawRat.ltProp r s at hrs
  change RawRat.ltProp (RawRat.add p r) (RawRat.add q s)
  unfold RawRat.ltProp RawRat.add at *
  have hp := p.den_pos
  have hq := q.den_pos
  have hr := r.den_pos
  have hs := s.den_pos
  have h1 : (p.num * q.den) * (r.den * s.den) <
            (q.num * p.den) * (r.den * s.den) :=
    Int.mul_lt_mul_of_pos_right hpq (Int.mul_pos hr hs)
  have h2 : (r.num * s.den) * (p.den * q.den) <
            (s.num * r.den) * (p.den * q.den) :=
    Int.mul_lt_mul_of_pos_right hrs (Int.mul_pos hp hq)
  grind

theorem add_le_add_right (a b c : QRat) : a ≤ b ↔ a + c ≤ b + c := by
  constructor
  · intro h
    exact add_le_add h (le_refl c)
  · intro h
    have h' := add_le_add h (le_refl (-c))
    have e1 : (a + c) + (-c) = a := by rw [add_assoc, add_neg_cancel, add_zero]
    have e2 : (b + c) + (-c) = b := by rw [add_assoc, add_neg_cancel, add_zero]
    rw [e1, e2] at h'
    exact h'

theorem sq_nonneg (a : QRat) : (0 : QRat) ≤ a * a := by
  refine Quotient.inductionOn a (fun p => ?_)
  change RawRat.leProp (RawRat.ofInt 0) (RawRat.mul p p)
  unfold RawRat.leProp RawRat.ofInt RawRat.mul
  dsimp
  cases Int.lt_trichotomy p.num 0 with
  | inl hneg =>
    have hpos := Int.mul_pos_of_neg_of_neg hneg hneg
    omega
  | inr hrest =>
    cases hrest with
    | inl hzero => rw [hzero]; omega
    | inr hpos =>
      have hpos2 := Int.mul_pos hpos hpos
      omega

theorem sq_pos_of_ne_zero {a : QRat} (hne : a ≠ 0) : (0 : QRat) < a * a := by
  refine Quotient.inductionOn a (fun p hp => ?_) hne
  change RawRat.ltProp (RawRat.ofInt 0) (RawRat.mul p p)
  unfold RawRat.ltProp RawRat.ofInt RawRat.mul
  dsimp
  have hnum : p.num ≠ 0 := by
    intro hz
    apply hp
    apply Quotient.sound
    change RawRat.Eqv p (RawRat.ofInt 0)
    unfold RawRat.Eqv RawRat.ofInt
    dsimp
    omega
  have hsq : 0 < p.num * p.num := by
    cases Int.lt_trichotomy p.num 0 with
    | inl hneg => exact Int.mul_pos_of_neg_of_neg hneg hneg
    | inr hrest =>
      cases hrest with
      | inl hz => exact absurd hz hnum
      | inr hpos => exact Int.mul_pos hpos hpos
  omega

theorem mul_nonneg {a b : QRat} (ha : (0 : QRat) ≤ a) (hb : (0 : QRat) ≤ b) :
    (0 : QRat) ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun p q hp hq => ?_) ha hb
  change RawRat.leProp (RawRat.ofInt 0) p at hp
  change RawRat.leProp (RawRat.ofInt 0) q at hq
  change RawRat.leProp (RawRat.ofInt 0) (RawRat.mul p q)
  unfold RawRat.leProp RawRat.ofInt RawRat.mul at *
  dsimp at *
  have hp0 : 0 ≤ p.num := by omega
  have hq0 : 0 ≤ q.num := by omega
  have hprod : 0 ≤ p.num * q.num := Int.mul_nonneg hp0 hq0
  omega

theorem mul_le_mul_of_nonneg_left {a b c : QRat} (hc : (0 : QRat) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have hdiff : (0 : QRat) ≤ b - a := by
    have h1 := (add_le_add_right a b (-a)).mp hab
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1
  have hprod : (0 : QRat) ≤ c * (b - a) := mul_nonneg hc hdiff
  rw [mul_sub] at hprod
  have h2 := add_le_add hprod (le_refl (c * a))
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h2
  exact h2

theorem neg_nonpos_of_nonneg {a : QRat} (ha : (0 : QRat) ≤ a) : -a ≤ (0 : QRat) := by
  have h := (add_le_add_right 0 a (-a)).mp ha
  rw [zero_add, add_neg_cancel] at h
  exact h

theorem neg_lt_zero_of_pos {a : QRat} (ha : (0 : QRat) < a) : -a < (0 : QRat) := by
  refine Quotient.inductionOn a (fun p hp => ?_) ha
  change RawRat.ltProp (RawRat.ofInt 0) p at hp
  change RawRat.ltProp (RawRat.neg p) (RawRat.ofInt 0)
  unfold RawRat.ltProp RawRat.ofInt RawRat.neg at *
  dsimp at *
  omega

theorem mul_le_mul_of_nonneg_right {a b c : QRat} (hab : a ≤ b) (hc : (0 : QRat) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc hab

/-- Exact rational absolute value `|a| ∈ QRat`. -/
def abs (a : QRat) : QRat :=
  if (0 : QRat) ≤ a then a else -a

theorem abs_of_nonneg {a : QRat} (h : (0 : QRat) ≤ a) : abs a = a :=
  if_pos h

theorem abs_nonneg (a : QRat) : (0 : QRat) ≤ abs a := by
  unfold abs
  by_cases h : (0 : QRat) ≤ a
  · rw [if_pos h]; exact h
  · rw [if_neg h]
    rcases le_total 0 a with hpos | hneg
    · exact absurd hpos h
    · have h1 := (add_le_add_right a 0 (-a)).mp hneg
      rw [add_neg_cancel, zero_add] at h1
      exact h1

theorem le_abs_self (a : QRat) : a ≤ abs a := by
  unfold abs
  by_cases h : (0 : QRat) ≤ a
  · rw [if_pos h]; exact le_refl a
  · rw [if_neg h]
    rcases le_total 0 a with hpos | hneg
    · exact absurd hpos h
    · have h0 : (0 : QRat) ≤ -a := by
        have h1 := (add_le_add_right a 0 (-a)).mp hneg
        rw [add_neg_cancel, zero_add] at h1
        exact h1
      exact le_trans hneg h0

theorem neg_le_abs_self (a : QRat) : -a ≤ abs a := by
  unfold abs
  by_cases h : (0 : QRat) ≤ a
  · rw [if_pos h]
    exact le_trans (neg_nonpos_of_nonneg h) h
  · rw [if_neg h]; exact le_refl (-a)

theorem abs_le_iff {a b : QRat} : abs a ≤ b ↔ (-b ≤ a ∧ a ≤ b) := by
  constructor
  · intro hab
    have h1 : a ≤ b := le_trans (le_abs_self a) hab
    have h2 : -a ≤ b := le_trans (neg_le_abs_self a) hab
    have h3 : -b ≤ a := by
      have hsub := add_le_add h2 (le_refl (a + (-b)))
      have eL : (-a) + (a + (-b)) = -b := by rw [← add_assoc, neg_add_cancel, zero_add]
      have eR : b + (a + (-b)) = a := by
        rw [add_comm a (-b), ← add_assoc, add_neg_cancel, zero_add]
      rw [eL, eR] at hsub
      exact hsub
    exact ⟨h3, h1⟩
  · rintro ⟨hlow, hhigh⟩
    unfold abs
    by_cases h : (0 : QRat) ≤ a
    · rw [if_pos h]; exact hhigh
    · rw [if_neg h]
      have hsub := add_le_add hlow (le_refl (b + (-a)))
      have eL : (-b) + (b + (-a)) = -a := by rw [← add_assoc, neg_add_cancel, zero_add]
      have eR : a + (b + (-a)) = b := by
        rw [add_comm b (-a), ← add_assoc, add_neg_cancel, zero_add]
      rw [eL, eR] at hsub
      exact hsub

theorem abs_add_le (a b : QRat) : abs (a + b) ≤ abs a + abs b := by
  apply abs_le_iff.mpr
  constructor
  · have h1 := neg_le_abs_self a
    have h2 := neg_le_abs_self b
    have hsum := add_le_add h1 h2
    have hneg : -(abs a + abs b) ≤ a + b := by
      have hsub := add_le_add hsum (le_refl ((a + b) + (-(abs a + abs b))))
      have eL : ((-a) + (-b)) + ((a + b) + (-(abs a + abs b))) = -(abs a + abs b) := by
        rw [← neg_add a b, ← add_assoc (-(a + b)) (a + b), neg_add_cancel, zero_add]
      have eR : (abs a + abs b) + ((a + b) + (-(abs a + abs b))) = a + b := by
        rw [add_comm (a + b) (-(abs a + abs b)), ← add_assoc, add_neg_cancel, zero_add]
      rw [eL, eR] at hsub
      exact hsub
    exact hneg
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_neg (a : QRat) : abs (-a) = abs a := by
  apply le_antisymm
  · refine abs_le_iff.mpr ⟨?_, neg_le_abs_self a⟩
    have h1 := le_abs_self a
    have hsub := add_le_add h1 (le_refl ((-a) + (-(abs a))))
    have eL : a + ((-a) + -(abs a)) = -(abs a) := by rw [← add_assoc, add_neg_cancel, zero_add]
    have eR : abs a + ((-a) + -(abs a)) = -a := by
      rw [add_comm (-a) _, ← add_assoc, add_neg_cancel, zero_add]
    rw [eL, eR] at hsub
    exact hsub
  · refine abs_le_iff.mpr ⟨?_, ?_⟩
    · have h1 := le_abs_self (-a)
      have hsub := add_le_add h1 (le_refl (a + (-(abs (-a)))))
      have eL : (-a) + (a + -(abs (-a))) = -(abs (-a)) := by rw [← add_assoc, neg_add_cancel, zero_add]
      have eR : abs (-a) + (a + -(abs (-a))) = a := by
        rw [add_comm a _, ← add_assoc, add_neg_cancel, zero_add]
      rw [eL, eR] at hsub
      exact hsub
    · have h2 := neg_le_abs_self (-a)
      rwa [neg_neg] at h2

private theorem nonneg_neg_of_not_nonneg {a : QRat} (h : ¬ ((0 : QRat) ≤ a)) : (0 : QRat) ≤ -a := by
  rcases le_total 0 a with hp | hn
  · exact absurd hp h
  · have h1 := (add_le_add_right a 0 (-a)).mp hn
    rw [add_neg_cancel, zero_add] at h1
    exact h1

theorem abs_mul (a b : QRat) : abs (a * b) = abs a * abs b := by
  by_cases ha : (0 : QRat) ≤ a <;> by_cases hb : (0 : QRat) ≤ b
  · have hab : (0 : QRat) ≤ a * b := mul_nonneg ha hb
    rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hab]
  · have hnb : (0 : QRat) ≤ -b := nonneg_neg_of_not_nonneg hb
    have hab : (0 : QRat) ≤ a * (-b) := mul_nonneg ha hnb
    have heq : a * b = -(a * (-b)) := by rw [mul_neg, neg_neg]
    have habs_b : abs b = -b := by unfold abs; exact if_neg hb
    rw [heq, abs_neg, abs_of_nonneg hab, abs_of_nonneg ha, habs_b]
  · have hna : (0 : QRat) ≤ -a := nonneg_neg_of_not_nonneg ha
    have hab : (0 : QRat) ≤ (-a) * b := mul_nonneg hna hb
    have heq : a * b = -((-a) * b) := by rw [neg_mul, neg_neg]
    have habs_a : abs a = -a := by unfold abs; exact if_neg ha
    rw [heq, abs_neg, abs_of_nonneg hab, habs_a, abs_of_nonneg hb]
  · have hna : (0 : QRat) ≤ -a := nonneg_neg_of_not_nonneg ha
    have hnb : (0 : QRat) ≤ -b := nonneg_neg_of_not_nonneg hb
    have hab : (0 : QRat) ≤ (-a) * (-b) := mul_nonneg hna hnb
    have heq : a * b = (-a) * (-b) := by rw [neg_mul, mul_neg, neg_neg]
    have habs_a : abs a = -a := by unfold abs; exact if_neg ha
    have habs_b : abs b = -b := by unfold abs; exact if_neg hb
    rw [heq, abs_of_nonneg hab, habs_a, habs_b]

end QRat

/-! ## Finite Summation, Rational `n`-Vectors `FinVec`, and `m × n` Matrices `FinMat` -/

/-- Exact rational summation `∑_{i < n} f(i)` over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → QRat) → QRat
  | 0, _     => 0
  | n + 1, f => finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : QRat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_congr {n : Nat} {f g : Fin n → QRat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, h ⟨n, Nat.lt_succ_self n⟩]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

theorem finSum_add (n : Nat) (f g : Fin n → QRat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    let sf := finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sg := finSum n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let fn := f ⟨n, Nat.lt_succ_self n⟩
    let gn := g ⟨n, Nat.lt_succ_self n⟩
    change (sf + sg) + (fn + gn) = (sf + fn) + (sg + gn)
    calc
      (sf + sg) + (fn + gn) = ((sf + sg) + fn) + gn := by rw [← QRat.add_assoc]
      _ = (sf + (sg + fn)) + gn := by rw [QRat.add_assoc sf sg fn]
      _ = (sf + (fn + sg)) + gn := by rw [QRat.add_comm sg fn]
      _ = ((sf + fn) + sg) + gn := by rw [← QRat.add_assoc sf fn sg]
      _ = (sf + fn) + (sg + gn) := by rw [QRat.add_assoc]

theorem finSum_neg (n : Nat) (f : Fin n → QRat) :
    finSum n (fun i => -(f i)) = -(finSum n f) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), QRat.neg_add]

theorem finSum_sub (n : Nat) (f g : Fin n → QRat) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  simp only [QRat.sub_eq_add_neg]
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left (n : Nat) (c : QRat) (f : Fin n → QRat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), QRat.mul_add]

theorem finSum_mul_right (n : Nat) (f : Fin n → QRat) (c : QRat) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), QRat.add_mul]

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → QRat) :
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← finSum_add]

theorem finSum_nonneg (n : Nat) (f : Fin n → QRat) (h : ∀ i, (0 : QRat) ≤ f i) :
    (0 : QRat) ≤ finSum n f := by
  induction n with
  | zero => exact QRat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    have hsum := QRat.add_le_add h1 h2
    rw [QRat.zero_add] at hsum
    exact hsum

theorem finSum_le {n : Nat} {f g : Fin n → QRat} (h : ∀ i : Fin n, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact QRat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact QRat.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem abs_finSum_le : ∀ (n : Nat) (f : Fin n → QRat),
    QRat.abs (finSum n f) ≤ finSum n (fun i => QRat.abs (f i))
  | 0, _ => by simp [finSum, QRat.abs, QRat.le_refl]
  | n + 1, f => by
    simp only [finSum]
    exact QRat.le_trans (QRat.abs_add_le _ _)
      (QRat.add_le_add (abs_finSum_le n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                       (QRat.le_refl _))

/-- Exact length-`n` vector over `QRat`. -/
abbrev FinVec (n : Nat) := Fin n → QRat

/-- Exact rectangular `m × n` matrix over `QRat`. -/
abbrev FinMat (m n : Nat) := Fin m → Fin n → QRat

namespace FinVec

def zero (n : Nat) : FinVec n := fun _ => 0

def add {n : Nat} (u v : FinVec n) : FinVec n := fun i => u i + v i

def sub {n : Nat} (u v : FinVec n) : FinVec n := fun i => u i - v i

def smul {n : Nat} (c : QRat) (u : FinVec n) : FinVec n := fun i => c * u i

def dot {n : Nat} (u v : FinVec n) : QRat := finSum n (fun i => u i * v i)

theorem dot_comm {n : Nat} (u v : FinVec n) : dot u v = dot v u := by
  unfold dot
  exact finSum_congr (fun i => QRat.mul_comm (u i) (v i))

theorem dot_add_left {n : Nat} (u v w : FinVec n) :
    dot (add u v) w = dot u w + dot v w := by
  unfold dot add
  rw [← finSum_add]
  exact finSum_congr (fun i => QRat.add_mul (u i) (v i) (w i))

theorem dot_add_right {n : Nat} (u v w : FinVec n) :
    dot u (add v w) = dot u v + dot u w := by
  unfold dot add
  rw [← finSum_add]
  exact finSum_congr (fun i => QRat.mul_add (u i) (v i) (w i))

theorem dot_sub_left {n : Nat} (u v w : FinVec n) :
    dot (sub u v) w = dot u w - dot v w := by
  unfold dot sub
  rw [← finSum_sub]
  exact finSum_congr (fun i => QRat.sub_mul (u i) (v i) (w i))

theorem dot_sub_right {n : Nat} (u v w : FinVec n) :
    dot u (sub v w) = dot u v - dot u w := by
  unfold dot sub
  rw [← finSum_sub]
  exact finSum_congr (fun i => QRat.mul_sub (u i) (v i) (w i))

theorem dot_smul_left {n : Nat} (c : QRat) (u v : FinVec n) :
    dot (smul c u) v = c * dot u v := by
  unfold dot smul
  rw [← finSum_mul_left]
  exact finSum_congr (fun i => QRat.mul_assoc c (u i) (v i))

theorem dot_smul_right {n : Nat} (c : QRat) (u v : FinVec n) :
    dot u (smul c v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_self_nonneg {n : Nat} (u : FinVec n) : (0 : QRat) ≤ dot u u := by
  exact finSum_nonneg n (fun i => u i * u i) (fun i => QRat.sq_nonneg (u i))

end FinVec

namespace FinMat

def zero (m n : Nat) : FinMat m n := fun _ _ => 0

def eye (n : Nat) : FinMat n n :=
  fun i j => if i = j then 1 else 0

def transpose {m n : Nat} (A : FinMat m n) : FinMat n m :=
  fun i j => A j i

def add {m n : Nat} (A B : FinMat m n) : FinMat m n :=
  fun i j => A i j + B i j

def sub {m n : Nat} (A B : FinMat m n) : FinMat m n :=
  fun i j => A i j - B i j

def neg {m n : Nat} (A : FinMat m n) : FinMat m n :=
  fun i j => -(A i j)

def smul {m n : Nat} (c : QRat) (A : FinMat m n) : FinMat m n :=
  fun i j => c * A i j

def mul {m k n : Nat} (A : FinMat m k) (B : FinMat k n) : FinMat m n :=
  fun i j => finSum k (fun s => A i s * B s j)

def mulVec {m n : Nat} (A : FinMat m n) (v : FinVec n) : FinVec m :=
  fun i => finSum n (fun j => A i j * v j)

def trace {n : Nat} (A : FinMat n n) : QRat :=
  finSum n (fun i => A i i)

def frobInner {m n : Nat} (A B : FinMat m n) : QRat :=
  finSum m (fun i => finSum n (fun j => A i j * B i j))

def quadForm {d : Nat} (M : FinMat d d) (x : FinVec d) : QRat :=
  FinVec.dot x (mulVec M x)

theorem ext {m n : Nat} {A B : FinMat m n} (h : ∀ i j, A i j = B i j) : A = B := by
  funext i j
  exact h i j

theorem transpose_transpose {m n : Nat} (A : FinMat m n) :
    transpose (transpose A) = A := rfl

theorem transpose_add {m n : Nat} (A B : FinMat m n) :
    transpose (add A B) = add (transpose A) (transpose B) := rfl

theorem transpose_sub {m n : Nat} (A B : FinMat m n) :
    transpose (sub A B) = sub (transpose A) (transpose B) := rfl

theorem transpose_mul {m k n : Nat} (A : FinMat m k) (B : FinMat k n) :
    transpose (mul A B) = mul (transpose B) (transpose A) := by
  apply ext
  intro i j
  unfold transpose mul
  exact finSum_congr (fun s => QRat.mul_comm (A j s) (B s i))

theorem mul_assoc {m k l n : Nat} (A : FinMat m k) (B : FinMat k l) (C : FinMat l n) :
    mul (mul A B) C = mul A (mul B C) := by
  apply ext
  intro i j
  unfold mul
  have hL : finSum l (fun t => finSum k (fun s => A i s * B s t) * C t j) =
            finSum l (fun t => finSum k (fun s => (A i s * B s t) * C t j)) :=
    finSum_congr (fun t => (finSum_mul_right k (fun s => A i s * B s t) (C t j)).symm)
  have hR : finSum k (fun s => A i s * finSum l (fun t => B s t * C t j)) =
            finSum k (fun s => finSum l (fun t => A i s * (B s t * C t j))) :=
    finSum_congr (fun s => (finSum_mul_left l (A i s) (fun t => B s t * C t j)).symm)
  rw [hL, hR, finSum_swap]
  exact finSum_congr (fun s => finSum_congr (fun t => QRat.mul_assoc (A i s) (B s t) (C t j)))

theorem mul_add {m k n : Nat} (A : FinMat m k) (B C : FinMat k n) :
    mul A (add B C) = add (mul A B) (mul A C) := by
  apply ext
  intro i j
  unfold mul add
  rw [← finSum_add]
  exact finSum_congr (fun s => QRat.mul_add (A i s) (B s j) (C s j))

theorem add_mul {m k n : Nat} (A B : FinMat m k) (C : FinMat k n) :
    mul (add A B) C = add (mul A C) (mul B C) := by
  apply ext
  intro i j
  unfold mul add
  rw [← finSum_add]
  exact finSum_congr (fun s => QRat.add_mul (A i s) (B i s) (C s j))

theorem mul_sub {m k n : Nat} (A : FinMat m k) (B C : FinMat k n) :
    mul A (sub B C) = sub (mul A B) (mul A C) := by
  apply ext
  intro i j
  unfold mul sub
  rw [← finSum_sub]
  exact finSum_congr (fun s => QRat.mul_sub (A i s) (B s j) (C s j))

theorem sub_mul {m k n : Nat} (A B : FinMat m k) (C : FinMat k n) :
    mul (sub A B) C = sub (mul A C) (mul B C) := by
  apply ext
  intro i j
  unfold mul sub
  rw [← finSum_sub]
  exact finSum_congr (fun s => QRat.sub_mul (A i s) (B i s) (C s j))

theorem finSum_ite_eq : ∀ (n : Nat) (j : Fin n) (f : Fin n → QRat),
    finSum n (fun s => if s = j then f s else 0) = f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
    simp only [finSum]
    by_cases hj : j.val = n
    · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
      subst hjeq
      have hzero : finSum n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) = 0 := by
        have hcong : finSum n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) =
                     finSum n (fun _ => (0 : QRat)) := by
          apply finSum_congr
          intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h
            have hv : i.val = n := congrArg Fin.val h
            omega
          exact if_neg hne
        rw [hcong, finSum_zero]
      rw [hzero]
      simp
    · have hjlt : j.val < n := by omega
      have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro h
        have hv : n = j.val := congrArg Fin.val h
        omega
      have ih := finSum_ite_eq n ⟨j.val, hjlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have hsum : finSum n (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) =
                  finSum n (fun i => if i = ⟨j.val, hjlt⟩ then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) := by
        apply finSum_congr
        intro i
        by_cases hi : i.val = j.val
        · have e1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = j := Fin.ext hi
          have e2 : i = ⟨j.val, hjlt⟩ := Fin.ext hi
          rw [if_pos e1, if_pos e2]
        · have e1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ j := fun h => hi (congrArg Fin.val h)
          have e2 : i ≠ ⟨j.val, hjlt⟩ := fun h => hi (congrArg Fin.val h)
          rw [if_neg e1, if_neg e2]
      rw [hsum, ih]
      simp [hlast]

theorem mul_eye {m n : Nat} (A : FinMat m n) : mul A (eye n) = A := by
  apply ext
  intro i j
  unfold mul eye
  have h : finSum n (fun s => A i s * (if s = j then 1 else 0)) =
           finSum n (fun s => if s = j then A i s else 0) := by
    apply finSum_congr
    intro s
    by_cases hs : s = j <;> simp [hs]
  rw [h, finSum_ite_eq]

theorem eye_mul {m n : Nat} (A : FinMat m n) : mul (eye m) A = A := by
  apply ext
  intro i j
  unfold mul eye
  have h : finSum m (fun s => (if i = s then 1 else 0) * A s j) =
           finSum m (fun s => if s = i then A s j else 0) := by
    apply finSum_congr
    intro s
    by_cases hs : s = i
    · subst hs; simp
    · have h' : i ≠ s := fun e => hs e.symm
      simp [hs, h']
  rw [h, finSum_ite_eq]

theorem mulVec_eye {n : Nat} (v : FinVec n) : mulVec (eye n) v = v := by
  funext i
  unfold mulVec eye
  have h : finSum n (fun j => (if i = j then 1 else 0) * v j) =
           finSum n (fun j => if j = i then v j else 0) := by
    apply finSum_congr
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · have h' : i ≠ j := fun e => hj e.symm
      simp [hj, h']
  rw [h, finSum_ite_eq]

theorem mulVec_mul {m k n : Nat} (A : FinMat m k) (B : FinMat k n) (v : FinVec n) :
    mulVec (mul A B) v = mulVec A (mulVec B v) := by
  funext i
  unfold mulVec mul
  have hL : finSum n (fun j => finSum k (fun s => A i s * B s j) * v j) =
            finSum n (fun j => finSum k (fun s => (A i s * B s j) * v j)) :=
    finSum_congr (fun j => (finSum_mul_right k (fun s => A i s * B s j) (v j)).symm)
  have hR : finSum k (fun s => A i s * finSum n (fun j => B s j * v j)) =
            finSum k (fun s => finSum n (fun j => A i s * (B s j * v j))) :=
    finSum_congr (fun s => (finSum_mul_left n (A i s) (fun j => B s j * v j)).symm)
  rw [hL, hR, finSum_swap]
  exact finSum_congr (fun s => finSum_congr (fun j => QRat.mul_assoc (A i s) (B s j) (v j)))

theorem dot_transpose_mulVec {m n : Nat} (G : FinMat m n) (r : FinVec m) (a : FinVec n) :
    FinVec.dot (mulVec (transpose G) r) a = FinVec.dot r (mulVec G a) := by
  unfold FinVec.dot mulVec transpose
  have hL : finSum n (fun j => finSum m (fun i => G i j * r i) * a j) =
            finSum n (fun j => finSum m (fun i => r i * (G i j * a j))) := by
    apply finSum_congr
    intro j
    rw [← finSum_mul_right]
    apply finSum_congr
    intro i
    calc
      (G i j * r i) * a j = (r i * G i j) * a j := by rw [QRat.mul_comm (G i j) (r i)]
      _ = r i * (G i j * a j) := by rw [QRat.mul_assoc]
  have hR : finSum m (fun i => r i * finSum n (fun j => G i j * a j)) =
            finSum m (fun i => finSum n (fun j => r i * (G i j * a j))) :=
    finSum_congr (fun i => (finSum_mul_left n (r i) (fun j => G i j * a j)).symm)
  rw [hL, hR, finSum_swap]

theorem trace_transpose {n : Nat} (A : FinMat n n) :
    trace (transpose A) = trace A := rfl

theorem frobInner_eq_trace_transpose_mul {m n : Nat} (A B : FinMat m n) :
    frobInner A B = trace (mul (transpose A) B) := by
  unfold frobInner trace mul transpose
  rw [finSum_swap]

theorem frobInner_comm {m n : Nat} (A B : FinMat m n) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  exact finSum_congr (fun i => finSum_congr (fun j => QRat.mul_comm (A i j) (B i j)))

theorem mulVec_add {m n : Nat} (A : FinMat m n) (u v : FinVec n) :
    mulVec A (FinVec.add u v) = FinVec.add (mulVec A u) (mulVec A v) := by
  funext i
  unfold mulVec FinVec.add
  rw [← finSum_add]
  exact finSum_congr (fun j => QRat.mul_add (A i j) (u j) (v j))

theorem mulVec_sub {m n : Nat} (A : FinMat m n) (u v : FinVec n) :
    mulVec A (FinVec.sub u v) = FinVec.sub (mulVec A u) (mulVec A v) := by
  funext i
  unfold mulVec FinVec.sub
  rw [← finSum_sub]
  exact finSum_congr (fun j => QRat.mul_sub (A i j) (u j) (v j))

theorem mulVec_smul {m n : Nat} (A : FinMat m n) (c : QRat) (u : FinVec n) :
    mulVec A (FinVec.smul c u) = FinVec.smul c (mulVec A u) := by
  funext i
  unfold mulVec FinVec.smul
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => by
    calc
      A i j * (c * u j) = (A i j * c) * u j := by rw [← QRat.mul_assoc]
      _ = (c * A i j) * u j := by rw [QRat.mul_comm (A i j) c]
      _ = c * (A i j * u j) := by rw [QRat.mul_assoc])

end FinMat

/-! ## Order-Erased Exact Finite Set Carrier (`ExactFiniteSet`)

Quotienting `{ entries : List α // entries.Nodup }` by `List.Perm` provides true
extensional finite sets (`left = right ↔ ∀ x, x ∈ left ↔ x ∈ right`) with decidable
equality, cardinality, and union over pure Lean 4 `Init` (zero Mathlib dependency). -/

section ExactFiniteSetDiscipline

universe u
variable {Element : Type u} [DecidableEq Element]

def elementMem (closed : List Element) (element : Element) : Bool :=
  closed.any fun candidate => decide (candidate = element)

theorem elementMem_iff {closed : List Element} {element : Element} :
    elementMem closed element = true ↔ element ∈ closed := by
  simp [elementMem]

def pushNewElement (closed : List Element) (element : Element) : List Element :=
  if elementMem closed element then closed else closed ++ [element]

theorem mem_pushNewElement_self (closed : List Element) (element : Element) :
    element ∈ pushNewElement closed element := by
  by_cases present : elementMem closed element = true
  · simpa [pushNewElement, present] using elementMem_iff.mp present
  · simp [pushNewElement, present]

theorem mem_pushNewElement_of_mem {closed : List Element} {element candidate : Element}
    (member : candidate ∈ closed) : candidate ∈ pushNewElement closed element := by
  by_cases present : elementMem closed element = true
  · simpa [pushNewElement, present] using member
  · simp only [pushNewElement, present, if_false, Bool.false_eq_true]
    exact List.mem_append.mpr (.inl member)

theorem mem_or_eq_of_mem_pushNewElement {closed : List Element} {element candidate : Element}
    (member : candidate ∈ pushNewElement closed element) :
    candidate ∈ closed ∨ candidate = element := by
  by_cases present : elementMem closed element = true
  · exact .inl (by simpa [pushNewElement, present] using member)
  · simp only [pushNewElement, present, if_false, Bool.false_eq_true] at member
    rcases List.mem_append.mp member with direct | appended
    · exact .inl direct
    · exact .inr (by simpa using appended)

theorem mem_foldl_pushNewElement_of_mem (elements : List Element)
    {closed : List Element} {candidate : Element} (member : candidate ∈ closed) :
    candidate ∈ elements.foldl pushNewElement closed := by
  induction elements generalizing closed with
  | nil => exact member
  | cons head tail ih => exact ih (mem_pushNewElement_of_mem member)

theorem mem_foldl_pushNewElement_of_mem_elements (elements : List Element)
    {closed : List Element} {candidate : Element} (member : candidate ∈ elements) :
    candidate ∈ elements.foldl pushNewElement closed := by
  induction elements generalizing closed with
  | nil => exact absurd member (by simp)
  | cons head tail ih =>
      rcases List.mem_cons.mp member with isHead | inTail
      · subst isHead
        exact mem_foldl_pushNewElement_of_mem tail (mem_pushNewElement_self closed candidate)
      · exact ih inTail

theorem mem_or_mem_of_mem_foldl_pushNewElement (elements : List Element)
    {closed : List Element} {candidate : Element}
    (member : candidate ∈ elements.foldl pushNewElement closed) :
    candidate ∈ closed ∨ candidate ∈ elements := by
  induction elements generalizing closed with
  | nil => exact .inl member
  | cons head tail ih =>
      rcases ih member with pushed | inTail
      · rcases mem_or_eq_of_mem_pushNewElement pushed with inClosed | isHead
        · exact .inl inClosed
        · exact .inr (by simp [isHead])
      · exact .inr (by simp [inTail])

omit [DecidableEq Element] in
theorem nodup_append_singleton {closed : List Element} {element : Element}
    (nodup : closed.Nodup) (absent : element ∉ closed) :
    (closed ++ [element]).Nodup := by
  induction closed with
  | nil => simp
  | cons head tail ih =>
      rcases List.nodup_cons.mp nodup with ⟨headAbsent, tailNodup⟩
      have elementNotHead : element ≠ head := fun eq => absent (by simp [eq])
      have tailAbsent : element ∉ tail := fun m => absent (by simp [m])
      refine List.nodup_cons.mpr ⟨?_, ih tailNodup tailAbsent⟩
      intro headMember
      rcases List.mem_append.mp headMember with inTail | inSingleton
      · exact headAbsent inTail
      · simp at inSingleton; exact elementNotHead inSingleton.symm

theorem nodup_pushNewElement {closed : List Element} (nodup : closed.Nodup) (element : Element) :
    (pushNewElement closed element).Nodup := by
  by_cases present : elementMem closed element = true
  · simpa [pushNewElement, present] using nodup
  · have absent : element ∉ closed := fun m => present (elementMem_iff.mpr m)
    simp only [pushNewElement, present, if_false, Bool.false_eq_true]
    exact nodup_append_singleton nodup absent

theorem nodup_foldl_pushNewElement (elements : List Element)
    {closed : List Element} (nodup : closed.Nodup) :
    (elements.foldl pushNewElement closed).Nodup := by
  induction elements generalizing closed with
  | nil => exact nodup
  | cons head tail ih => exact ih (nodup_pushNewElement nodup head)

def dedupeElements (elements : List Element) : List Element :=
  elements.foldl pushNewElement []

theorem nodup_dedupeElements (elements : List Element) :
    (dedupeElements elements).Nodup :=
  nodup_foldl_pushNewElement elements List.nodup_nil

theorem mem_dedupeElements_of_mem {elements : List Element} {candidate : Element}
    (member : candidate ∈ elements) : candidate ∈ dedupeElements elements :=
  mem_foldl_pushNewElement_of_mem_elements elements member

theorem mem_of_mem_dedupeElements {elements : List Element} {candidate : Element}
    (member : candidate ∈ dedupeElements elements) : candidate ∈ elements := by
  rcases mem_or_mem_of_mem_foldl_pushNewElement elements member with empty | inElements
  · exact absurd empty (by simp)
  · exact inElements

private structure NodupCarrier (α : Type u) where
  entries : List α
  nodup : entries.Nodup

private instance exactFiniteSetPermSetoid (α : Type u) : Setoid (NodupCarrier α) where
  r left right := left.entries.Perm right.entries
  iseqv := {
    refl := fun v => List.Perm.refl v.entries
    symm := fun r => r.symm
    trans := fun l r => l.trans r
  }

private instance [DecidableEq α] (left right : NodupCarrier α) : Decidable (left ≈ right) :=
  inferInstanceAs (Decidable (left.entries.Perm right.entries))

/-- Order-erased, duplicate-free finite set (`{ entries : List α // entries.Nodup } / List.Perm`). -/
def ExactFiniteSet (α : Type u) := Quotient (exactFiniteSetPermSetoid α)

instance : DecidableEq (ExactFiniteSet Element) := Quotient.decidableEq

def ExactFiniteSet.ofNodup {α : Type u} (entries : List α) (nodup : entries.Nodup) :
    ExactFiniteSet α :=
  Quotient.mk _ ⟨entries, nodup⟩

def ExactFiniteSet.ofList (entries : List Element) : ExactFiniteSet Element :=
  ExactFiniteSet.ofNodup (dedupeElements entries) (nodup_dedupeElements entries)

def ExactFiniteSet.Contains {α : Type u} (element : α) (finite : ExactFiniteSet α) : Prop :=
  Quotient.liftOn finite (fun c => element ∈ c.entries)
    (fun _ _ perm => propext perm.mem_iff)

instance {α : Type u} : Membership α (ExactFiniteSet α) where
  mem finite element := ExactFiniteSet.Contains element finite

theorem ExactFiniteSet.mem_ofNodup {α : Type u} (element : α)
    (entries : List α) (nodup : entries.Nodup) :
    element ∈ ExactFiniteSet.ofNodup entries nodup ↔ element ∈ entries := Iff.rfl

theorem ExactFiniteSet.mem_ofList (element : Element) (entries : List Element) :
    element ∈ ExactFiniteSet.ofList entries ↔ element ∈ entries := by
  constructor
  · exact mem_of_mem_dedupeElements
  · exact mem_dedupeElements_of_mem

def ExactFiniteSet.cardinality {α : Type u} (finite : ExactFiniteSet α) : Nat :=
  Quotient.liftOn finite (fun c => c.entries.length) (fun _ _ perm => perm.length_eq)

theorem ExactFiniteSet.ofNodup_permutation {α : Type u} {left right : List α}
    (leftNodup : left.Nodup) (rightNodup : right.Nodup) (perm : left.Perm right) :
    ExactFiniteSet.ofNodup left leftNodup = ExactFiniteSet.ofNodup right rightNodup :=
  Quotient.sound perm

private theorem nodup_perm_of_membership_exact {left right : List Element}
    (leftNodup : left.Nodup) (rightNodup : right.Nodup)
    (membershipExact : ∀ element, element ∈ left ↔ element ∈ right) :
    left.Perm right := by
  rw [List.perm_iff_count]
  intro element
  have leftAtMostOne := (List.nodup_iff_count.mp leftNodup) element
  have rightAtMostOne := (List.nodup_iff_count.mp rightNodup) element
  by_cases leftMember : element ∈ left
  · have rightMember := (membershipExact element).mp leftMember
    exact (Nat.le_antisymm leftAtMostOne (List.count_pos_iff.mpr leftMember)).trans
      (Nat.le_antisymm rightAtMostOne (List.count_pos_iff.mpr rightMember)).symm
  · have rightAbsent : element ∉ right := fun rm => leftMember ((membershipExact element).mpr rm)
    rw [List.count_eq_zero.mpr leftMember, List.count_eq_zero.mpr rightAbsent]

/-- Extensionality of `ExactFiniteSet`: two exact finite sets are equal iff they contain
    the exact same elements, erasing any construction-witness list permutation. -/
theorem ExactFiniteSet.extensional_equality (left right : ExactFiniteSet Element) :
    left = right ↔ ∀ element, element ∈ left ↔ element ∈ right := by
  refine Quotient.inductionOn
    (motive := fun l : ExactFiniteSet Element => l = right ↔ ∀ x, x ∈ l ↔ x ∈ right) left ?_
  intro lc
  refine Quotient.inductionOn
    (motive := fun r : ExactFiniteSet Element =>
      ExactFiniteSet.ofNodup lc.entries lc.nodup = r ↔
        ∀ x, x ∈ ExactFiniteSet.ofNodup lc.entries lc.nodup ↔ x ∈ r) right ?_
  intro rc
  constructor
  · intro exact element
    exact (Quotient.exact exact).mem_iff
  · intro memExact
    exact Quotient.sound (nodup_perm_of_membership_exact lc.nodup rc.nodup memExact)

def ExactFiniteSet.empty {α : Type u} : ExactFiniteSet α :=
  ExactFiniteSet.ofNodup [] List.nodup_nil

def ExactFiniteSet.union (left right : ExactFiniteSet Element) : ExactFiniteSet Element :=
  Quotient.liftOn₂ left right
    (fun lc rc => ExactFiniteSet.ofList (lc.entries ++ rc.entries))
    (by
      intro lc rc lc' rc' lp rp
      apply (ExactFiniteSet.extensional_equality _ _).mpr
      intro x
      simp only [ExactFiniteSet.mem_ofList, List.mem_append, lp.mem_iff, rp.mem_iff])

theorem ExactFiniteSet.mem_union_iff (element : Element) (left right : ExactFiniteSet Element) :
    element ∈ left.union right ↔ element ∈ left ∨ element ∈ right := by
  refine Quotient.inductionOn
    (motive := fun l : ExactFiniteSet Element => element ∈ l.union right ↔ element ∈ l ∨ element ∈ right) left ?_
  intro lc
  refine Quotient.inductionOn
    (motive := fun r : ExactFiniteSet Element =>
      element ∈ (ExactFiniteSet.ofNodup lc.entries lc.nodup).union r ↔
        element ∈ ExactFiniteSet.ofNodup lc.entries lc.nodup ∨ element ∈ r) right ?_
  intro rc
  change element ∈ ExactFiniteSet.ofList (lc.entries ++ rc.entries) ↔
    element ∈ lc.entries ∨ element ∈ rc.entries
  rw [ExactFiniteSet.mem_ofList, List.mem_append]

end ExactFiniteSetDiscipline

/-! ## Unique Index-Addressed Selection Carrier (`CandidateCarrier` for `addr`) -/

/-- Index-addressed finite candidate carrier `Fin size → Candidate` proving that
    `selectUnique?` succeeds iff a unique index satisfies the comparison vector. -/
structure CandidateCarrier (Candidate : Type) where
  size : Nat
  candidate : Fin size → Candidate

namespace CandidateCarrier

def matchingIndices {Candidate : Type} (c : CandidateCarrier Candidate)
    (vec : Fin c.size → Bool) : List (Fin c.size) :=
  (List.finRange c.size).filter vec

def selectUniqueIndex? {Candidate : Type} (c : CandidateCarrier Candidate)
    (vec : Fin c.size → Bool) : Option (Fin c.size) :=
  match c.matchingIndices vec with
  | [idx] => some idx
  | _ => none

private theorem nodup_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) {xs : List α} (hnd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, heq⟩
      exact hnd.1 (hf heq ▸ hx)

private theorem finRange_nodup_local : ∀ n : Nat, (List.finRange n).Nodup
  | 0 => by simp
  | n + 1 => by
      rw [List.finRange_succ_last, List.nodup_append]
      refine ⟨nodup_map_inj Fin.castSucc (fun _ _ h => Fin.castSucc_inj.mp h) (finRange_nodup_local n),
        by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy; subst hy
      rcases List.mem_map.mp hx with ⟨s, _, hs⟩
      intro heq
      exact (Fin.ne_of_lt (Fin.castSucc_lt_last s)) (hs.trans heq)

private theorem nodup_singleton_of_unique {α : Type}
    (xs : List α) (a : α) (hnd : xs.Nodup) (hmem : a ∈ xs)
    (huniq : ∀ x ∈ xs, x = a) : xs = [a] := by
  cases xs with
  | nil => simp at hmem
  | cons hd tl =>
      have hhd : hd = a := huniq hd (by simp)
      cases hhd
      cases tl with
      | nil => rfl
      | cons nxt rst =>
          have hnxt : nxt = a := huniq nxt (by simp)
          cases hnxt
          exact False.elim ((List.nodup_cons.mp hnd).1 (by simp))

theorem selectUniqueIndex?_eq_some_iff {Candidate : Type} (c : CandidateCarrier Candidate)
    (vec : Fin c.size → Bool) (idx : Fin c.size) :
    c.selectUniqueIndex? vec = some idx ↔
      vec idx = true ∧ (∀ other : Fin c.size, vec other = true → other = idx) := by
  constructor
  · intro hsel
    cases hlist : c.matchingIndices vec with
    | nil => simp [selectUniqueIndex?, hlist] at hsel
    | cons hd tl =>
        cases tl with
        | nil =>
            have hhd : hd = idx := by simpa [selectUniqueIndex?, hlist] using hsel
            cases hhd
            have hmemIdx : idx ∈ c.matchingIndices vec := by rw [hlist]; simp
            simp only [matchingIndices, List.mem_filter, List.mem_finRange, true_and] at hmemIdx
            refine ⟨hmemIdx, fun other hother => ?_⟩
            have hmemOther : other ∈ c.matchingIndices vec := by
              simp [matchingIndices, List.mem_finRange, hother]
            rw [hlist] at hmemOther
            simpa using hmemOther
        | cons _ _ => simp [selectUniqueIndex?, hlist] at hsel
  · rintro ⟨htrue, huniq⟩
    have hnd : (c.matchingIndices vec).Nodup :=
      List.Sublist.nodup List.filter_sublist (finRange_nodup_local c.size)
    have hmem : idx ∈ c.matchingIndices vec := by
      simp [matchingIndices, List.mem_finRange, htrue]
    have hlist : c.matchingIndices vec = [idx] :=
      nodup_singleton_of_unique _ idx hnd hmem (fun x hx => by
        simp only [matchingIndices, List.mem_filter, List.mem_finRange, true_and] at hx
        exact huniq x hx)
    simp [selectUniqueIndex?, hlist]

end CandidateCarrier

end QSD
