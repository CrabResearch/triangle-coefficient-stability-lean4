import Mathlib

/-!
# Formal renewal algebra for triangle coefficient stability

The outer power series variable is energy q. The polynomial variable is length z.
All division by a nonunit in the length-polynomial ring is justified by an
explicit identity. The length generating function lives in R[[q]][[z]].
-/

noncomputable section
namespace Proofs.TriangleCoefficientStability.TC_A2

open PowerSeries Finset Filter
open scoped BigOperators Topology

abbrev R := Polynomial ℤ
abbrev P := Polynomial R
abbrev S := PowerSeries R
abbrev T := PowerSeries P

def Z : T := C Polynomial.X
def liftQ : S →+* T := PowerSeries.map Polynomial.C
def u : R := Polynomial.X

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

@[simp] theorem coeff_lift (a : S) (n : ℕ) :
    coeff n (liftQ a) = Polynomial.C (coeff n a) := coeff_map _ _ _

@[simp] theorem cc_lift (a : S) :
    constantCoeff (liftQ a) = Polynomial.C (constantCoeff a) := by
  simpa only [coeff_zero_eq_constantCoeff] using coeff_lift a 0

@[simp] theorem cc_Z : constantCoeff Z = Polynomial.X := by simp [Z]

private theorem convolution {D : Type} [CommRing D] (f g : PowerSeries D) (n : ℕ) :
    coeff n (f*g) = (∑ i ∈ range n, coeff i f * coeff (n-i) g) +
      coeff n f * constantCoeff g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp only [tsub_self, coeff_zero_eq_constantCoeff]

/-! ## Division with remainder in the energy filtration -/

private def quotCoeff (f g : T) (n : ℕ) : P :=
  (coeff n f - ∑ i ∈ (range n).attach,
    quotCoeff f g i.val * coeff (n-i.val) g) /ₘ (Polynomial.X - Polynomial.C 1)
termination_by n
decreasing_by exact mem_range.mp i.property

private theorem division (f g : T) (hg : constantCoeff g = Polynomial.X - 1) :
    ∃ (b : T) (a : S), f = g*b + liftQ a := by
  let b : T := PowerSeries.mk (quotCoeff f g)
  let p := fun n => coeff n f - ∑ i ∈ range n, coeff i b * coeff (n-i) g
  refine ⟨b, PowerSeries.mk (fun n => (p n).eval 1), ?_⟩
  apply PowerSeries.ext
  intro n
  have hd : coeff n b = p n /ₘ (Polynomial.X - Polynomial.C 1) := by
    change coeff n (PowerSeries.mk _) = _
    rw [coeff_mk, quotCoeff]
    unfold p b
    simp only [coeff_mk]
    rw [sum_attach (range n) (fun i => quotCoeff f g i * coeff (n-i) g)]
  have he := Polynomial.X_sub_C_mul_divByMonic_eq_sub_modByMonic (p n) (1 : R)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, ← hd, map_one] at he
  rw [map_add, coeff_lift, coeff_mk, mul_comm g, convolution, hg,
    mul_comm (coeff n b), he]
  unfold p
  ring

private theorem unique_rem {g b : T} {a : S} (hg : constantCoeff g = Polynomial.X - 1)
    (h : g*b + liftQ a = 0) : a = 0 := by
  have hc (n : ℕ) : coeff n b = 0 ∧ coeff n a = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have ht := congrArg (coeff n) h
      rw [map_add, coeff_lift, mul_comm g, convolution, hg, map_zero,
        sum_eq_zero (fun i hi => by rw [(ih i (mem_range.mp hi)).1, zero_mul]), zero_add] at ht
      have ha := congrArg (Polynomial.eval (1 : R)) ht
      simp at ha
      rw [ha, map_zero, add_zero] at ht
      exact ⟨(mul_eq_zero.mp ht).resolve_right (by
        simpa using Polynomial.X_sub_C_ne_zero (1 : R)), ha⟩
  exact PowerSeries.ext fun n => by rw [(hc n).2, map_zero]

/-- Substitution in the length variable, characterized by the remainder at z = r. -/
def atRoot (r : S) (hr : constantCoeff r = 1) : T →+* S :=
  let g := Z - liftQ r
  have hg : constantCoeff g = Polynomial.X - 1 := by simp [g,hr]
  let b := fun f => (division f g hg).choose
  let a := fun f => (division f g hg).choose_spec.choose
  have H (f : T) : f = g * b f + liftQ (a f) := (division f g hg).choose_spec.choose_spec
  have eq (f : T) (y : S) (d : T) (h : f = g*d + liftQ y) : a f = y := by
    apply sub_eq_zero.mp
    apply unique_rem (b := b f - d) hg
    rw [map_sub]
    linear_combination h - H f
  { toFun := a
    map_one' := eq 1 1 0 (by simp)
    map_zero' := eq 0 0 0 (by simp)
    map_add' := fun x y => eq _ _ (b x + b y) (by
      rw [map_add]
      linear_combination H x + H y)
    map_mul' := fun x y => eq _ _ (b x*y + liftQ (a x)*b y) (by
      rw [map_mul]
      linear_combination y * H x + liftQ (a x) * H y) }

theorem atRoot_spec (r : S) (hr : constantCoeff r = 1) (f : T) :
    ∃ b, f = (Z - liftQ r) * b + liftQ (atRoot r hr f) := by
  have hg : constantCoeff (Z - liftQ r) = Polynomial.X - 1 := by simp [hr]
  exact ⟨_, (division f _ hg).choose_spec.choose_spec⟩

theorem atRoot_eq {r : S} (hr : constantCoeff r = 1) {f : T} {y : S} (b : T)
    (h : f = (Z - liftQ r) * b + liftQ y) : atRoot r hr f = y := by
  obtain ⟨c,hc⟩ := atRoot_spec r hr f
  apply sub_eq_zero.mp
  apply unique_rem (g := Z - liftQ r) (b := c - b) (by simp [hr])
  rw [map_sub]
  linear_combination h - hc

@[simp] theorem atRoot_lift (r : S) (hr : constantCoeff r = 1) (a : S) :
    atRoot r hr (liftQ a) = a := atRoot_eq hr 0 (by simp)

@[simp] theorem atRoot_Z (r : S) (hr : constantCoeff r = 1) :
    atRoot r hr Z = r := atRoot_eq hr 1 (by ring)

theorem cc_atRoot (r : S) (hr : constantCoeff r = 1) (f : T) :
    constantCoeff (atRoot r hr f) = (constantCoeff f).eval 1 := by
  obtain ⟨b,hb⟩ := atRoot_spec r hr f
  conv => rhs; rw [hb]
  simp [hr]

def dz (f : T) : T := PowerSeries.mk fun n => Polynomial.derivative (coeff n f)

theorem dz_mul (f g : T) : dz (f*g) = dz f * g + f * dz g := by
  apply PowerSeries.ext
  intro n
  simp only [dz, coeff_mk, coeff_mul, map_add, map_sum, Polynomial.derivative_mul,
    Finset.sum_add_distrib]

@[simp] theorem dz_sub (f g : T) : dz (f-g) = dz f - dz g := by
  apply PowerSeries.ext
  intro n
  simp [dz]

@[simp] theorem dz_lift (a : S) : dz (liftQ a) = 0 := by
  apply PowerSeries.ext
  intro n
  simp [dz]

@[simp] theorem dz_Z : dz Z = 1 := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [Z, dz, coeff_C, coeff_one, hn]

@[simp] theorem dz_one : dz 1 = 0 := by simpa using dz_lift 1

/-! ## Bounds and extraction of the top diagonal -/

def Bound (s d : ℕ) (f : T) : Prop := ∀ n, (coeff n f).natDegree ≤ s*n+d

def diagonal (s d : ℕ) (f : T) : S :=
  PowerSeries.mk fun n => (coeff n f).coeff (s*n+d)

variable {s d e : ℕ} {f g : T}

theorem Bound.mul (hf : Bound s d f) (hg : Bound s e g) : Bound s (d+e) (f*g) := by
  intro n
  rw [coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro p hp
  have he : p.1 + p.2 = n := by simpa using hp
  apply Polynomial.natDegree_mul_le.trans
  apply (Nat.add_le_add (hf p.1) (hg p.2)).trans
  rw [← he, Nat.mul_add]
  omega

theorem Bound.sub (hf : Bound s d f) (hg : Bound s d g) : Bound s d (f-g) := by
  intro n
  rw [map_sub]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hf n) (hg n))

theorem diagonal_mul (hf : Bound s d f) (hg : Bound s e g) :
    diagonal s (d+e) (f*g) = diagonal s d f * diagonal s e g := by
  apply PowerSeries.ext
  intro n
  simp only [diagonal, coeff_mk, coeff_mul, Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro p hp
  have he : p.1 + p.2 = n := by simpa using hp
  rw [show s*n+(d+e) = (s*p.1+d)+(s*p.2+e) by rw [← he, Nat.mul_add]; omega]
  exact Polynomial.coeff_mul_add_eq_of_natDegree_le (hf _) (hg _)

theorem diagonal_sub (s d : ℕ) (f g : T) :
    diagonal s d (f-g) = diagonal s d f - diagonal s d g := by
  apply PowerSeries.ext
  intro n
  simp [diagonal]

/-- A quotient has the expected bound whenever the constant polynomial of the
divisor has full degree. This also handles inversion (offset zero). -/
theorem quotient_bound {b : T} {a : S} (hf : Bound s (d+e) f) (hg : Bound s d g)
    (hnz : constantCoeff g ≠ 0) (hd : (constantCoeff g).natDegree = d) (h : f = g*b + liftQ a) :
    Bound s e b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ht := congrArg (coeff n) h
    rw [map_add, coeff_lift, mul_comm g, convolution] at ht
    have hsum : (∑ i ∈ range n, coeff i b * coeff (n-i) g).natDegree ≤ s*n+(d+e) := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      have hi' := mem_range.mp hi
      apply Polynomial.natDegree_mul_le.trans
      apply (Nat.add_le_add (ih i hi') (hg (n-i))).trans
      have hle := Nat.mul_le_mul_left s hi'.le
      rw [Nat.mul_sub]
      omega
    by_cases hb : coeff n b = 0
    · simp [hb]
    have hprod : coeff n b * constantCoeff g =
        coeff n f - (∑ i ∈ range n, coeff i b * coeff (n-i) g) - Polynomial.C (coeff n a) := by
      rw [ht]; ring
    have hu := (Polynomial.natDegree_sub_le (coeff n f -
        (∑ i ∈ range n, coeff i b * coeff (n-i) g)) (Polynomial.C (coeff n a))).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le (hf n) hsum))
        (by simp))
    rw [← hprod] at hu
    rw [Polynomial.natDegree_mul hb hnz, hd] at hu
    omega

/-! ## The pole, its uniqueness and its residue -/

structure Renewal (s : ℕ) (N U V W : T) : Prop where
  n0 : constantCoeff N = 1
  u0 : constantCoeff U = Polynomial.X
  v0 : constantCoeff V = 1
  w0 : constantCoeff W = Polynomial.X
  nb : Bound s 0 N
  ub : Bound s 1 U
  vb : Bound s 0 V
  wb : Bound s 1 W

/-- We use the sign convention M = zλ - 1. -/
def M (l : S) : T := Z * liftQ l - 1

structure Pole (N U V W : T) (r l A : S) (E H B : T) : Prop where
  r0 : constantCoeff r = 1
  l0 : constantCoeff l = 1
  rl : r*l = 1
  e0 : constantCoeff E = 1
  a0 : constantCoeff A = 1
  factor : W - 1 = M l * E
  product : U * V = E * H
  split : H = M l * (N - B) + liftQ A

variable {N U V W E H B : T} {r l A : S}

private theorem M_zero (hl : constantCoeff l = 1) :
    constantCoeff (M l) = Polynomial.X - 1 := by simp [M, hl]

private theorem Xne : (Polynomial.X : P) - 1 ≠ 0 := by
  simpa using Polynomial.X_sub_C_ne_zero (1 : R)

theorem formal_pole (h : Renewal s N U V W) :
    ∃ r l A E H B, Pole N U V W r l A E H B := by
  obtain ⟨Q,r,hQ⟩ := division Z (W-1) (by simp [h.w0])
  have h0 := congrArg constantCoeff hQ
  simp only [cc_Z, map_add, map_mul, map_sub, map_one, cc_lift, h.w0] at h0
  have hr : constantCoeff r = 1 := by
    have := congrArg (Polynomial.eval (1 : R)) h0
    simpa using this.symm
  have hq : constantCoeff Q = 1 := by
    apply mul_left_cancel₀ Xne
    rw [hr, map_one] at h0
    linear_combination -h0
  let l := r.invOfUnit 1
  have hl : r*l = 1 := mul_invOfUnit r 1 hr
  have hl0 : constantCoeff l = 1 := by
    simpa [hr] using congrArg constantCoeff hl
  let J := Q * liftQ l
  have hj : constantCoeff J = 1 := by simp [J, hq, hl0]
  let E := J.invOfUnit 1
  have he : J*E = 1 := mul_invOfUnit J 1 hj
  have he0 : constantCoeff E = 1 := by simpa [hj] using congrArg constantCoeff he
  have hm : M l = (W-1)*J := by
    unfold M J
    rw [hQ, add_mul, ← map_mul, hl, map_one]
    ring
  let H := J*(U*V)
  obtain ⟨D,A,hs⟩ := division H (M l) (M_zero hl0)
  have ha : constantCoeff A = 1 := by
    have hH : constantCoeff H = Polynomial.X := by simp [H,hj,h.u0,h.v0]
    rw [hs, map_add, map_mul, M_zero hl0, cc_lift] at hH
    simpa using congrArg (Polynomial.eval (1 : R)) hH
  refine ⟨r,l,A,E,H,N-D,hr,hl0,hl,he0,ha,?_,?_,?_⟩
  · rw [hm, mul_assoc, he, mul_one]
  · unfold H
    rw [← mul_assoc, mul_comm E, he, one_mul]
  · rwa [sub_sub_cancel]

theorem Pole.root (p : Pole N U V W r l A E H B) : atRoot r p.r0 W = 1 := by
  have ht := congrArg (atRoot r p.r0) p.factor
  simpa [M, p.rl, sub_eq_zero] using ht

theorem Pole.unique (p : Pole N U V W r l A E H B)
    (x : S) (hx : constantCoeff x = 1) (hw : atRoot x hx W = 1) : x = r := by
  have ht := congrArg (atRoot x hx) p.factor
  have he : atRoot x hx E ≠ 0 := by
    intro hh
    have := cc_atRoot x hx E
    simp [hh,p.e0] at this
  simp only [map_sub, hw, map_one, sub_self, M, map_mul, atRoot_Z, atRoot_lift] at ht
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right he)
  calc
    x = x * (r*l) := by rw [p.rl, mul_one]
    _ = r := by rw [mul_left_comm, hs, mul_one]

theorem Pole.residue (p : Pole N U V W r l A E H B) :
    let v := atRoot r p.r0
    constantCoeff (r * v (dz W)) = 1 ∧
      A * (r * v (dz W)) = v U * v V := by
  dsimp only
  have hd := congrArg (atRoot r p.r0) (congrArg dz p.factor)
  have hdz : atRoot r p.r0 (dz W) = l * atRoot r p.r0 E := by
    simpa [M, dz_mul, p.rl] using hd
  rw [hdz, ← mul_assoc r, p.rl, one_mul]
  constructor
  · rw [cc_atRoot, p.e0, Polynomial.eval_one]
  · have hu := congrArg (atRoot r p.r0) p.product
    simpa [p.split, M, p.rl, mul_comm] using hu.symm

theorem Pole.residue_formula (p : Pole N U V W r l A E H B) :
    let v := atRoot r p.r0
    A = v U * v V * (r * v (dz W)).invOfUnit 1 := by
  dsimp only
  rw [← p.residue.2, mul_assoc, mul_invOfUnit _ 1 p.residue.1, mul_one]

theorem bound_one (s d : ℕ) : Bound s d 1 := by
  intro n
  by_cases hn : n = 0 <;> simp [coeff_one, hn]

theorem bound_Z (s : ℕ) : Bound s 1 Z := by
  intro n
  by_cases hn : n = 0 <;> simp [Z, coeff_C, hn]

theorem bound_lift (s d : ℕ) (a : S) : Bound s d (liftQ a) := by
  intro n
  simp

theorem bound_M (s : ℕ) (l : S) : Bound s 1 (M l) :=
  ((bound_Z s).mul (bound_lift s 0 l)).sub (bound_one _ _)

theorem Pole.bounds (p : Pole N U V W r l A E H B) (h : Renewal s N U V W) :
    Bound s 0 E ∧ Bound s 1 H ∧ Bound s 0 B := by
  have hm := M_zero p.l0
  have hn : constantCoeff (M l) ≠ 0 := hm.symm ▸ Xne
  have hd : (constantCoeff (M l)).natDegree = 1 := by
    rw [hm]; simpa using Polynomial.natDegree_X_sub_C (1 : R)
  have he : Bound s 0 E :=
    quotient_bound (d := 1) (a := 0) (h.wb.sub (bound_one _ _)) (bound_M _ _) hn hd
      (by simp [p.factor])
  have hh : Bound s 1 H :=
    quotient_bound (d := 0) (a := 0) (h.ub.mul h.vb) he (by simp [p.e0])
      (by simp [p.e0]) (by simp [p.product])
  have hb : Bound s 0 (N-B) := quotient_bound (d := 1) hh (bound_M _ _) hn hd p.split
  exact ⟨he,hh,by simpa using h.nb.sub hb⟩

/-! ## Length generating functions, with no analytic evaluation -/

abbrev Rows := PowerSeries S

/-- Exchange the two coefficient extractions, embedding R[z][[q]] in R[[q]][[z]]. -/
def rows : T →+* Rows where
  toFun f := PowerSeries.mk fun n => PowerSeries.mk fun k => (coeff k f).coeff n
  map_one' := by
    apply PowerSeries.ext
    intro n
    apply PowerSeries.ext
    intro k
    by_cases hn : n = 0 <;> by_cases hk : k = 0 <;>
      simp [hn,hk,coeff_one,Polynomial.coeff_one]
  map_zero' := by
    apply PowerSeries.ext
    intro n
    apply PowerSeries.ext
    intro k
    simp
  map_add' := by
    intro f g
    apply PowerSeries.ext
    intro n
    apply PowerSeries.ext
    intro k
    simp
  map_mul' := by
    intro f g
    apply PowerSeries.ext
    intro n
    apply PowerSeries.ext
    intro k
    simp only [coeff_mk, coeff_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_mul, map_sum]
    rw [Finset.sum_comm]

@[simp] theorem coeff_rows (f : T) (n k : ℕ) :
    coeff k (coeff n (rows f)) = (coeff k f).coeff n := by
  change coeff k (coeff n (PowerSeries.mk (fun i => PowerSeries.mk fun j => (coeff j f).coeff i))) = _
  rw [coeff_mk, coeff_mk]

@[simp] theorem rows_Z : rows Z = X := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro k
  by_cases hn : n = 1 <;> by_cases hk : k = 0 <;>
    rw [coeff_rows] <;> simp [Z, coeff_C, coeff_X, hn,hk,Polynomial.coeff_X,coeff_one]
  all_goals omega

@[simp] theorem rows_lift (a : S) : rows (liftQ a) = C a := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro k
  rw [coeff_rows, coeff_lift]
  by_cases hn : n = 0 <;> simp [coeff_C,Polynomial.coeff_C,hn]

def F (N U V W : T) : Rows :=
  rows N + rows U * rows V * Ring.inverse (1 - rows W)

theorem denominator_unit (h : constantCoeff W = Polynomial.X) :
    IsUnit (1 - rows W) := by
  apply isUnit_iff_constantCoeff.mpr
  apply isUnit_iff_constantCoeff.mpr
  have hw : constantCoeff (constantCoeff (rows W)) = 0 := by
    simpa only [coeff_zero_eq_constantCoeff, h, Polynomial.coeff_X_zero] using coeff_rows W 0 0
  simp [hw]

theorem renewal_iff (h : constantCoeff W = Polynomial.X) (Y : Rows) :
    Y = F N U V W ↔ (Y - rows N) * (1 - rows W) = rows U * rows V := by
  obtain ⟨w,hw⟩ := denominator_unit h
  unfold F
  rw [← hw, Ring.inverse_unit]
  constructor
  · rintro rfl
    rw [add_sub_cancel_left, mul_assoc, Units.inv_mul, mul_one]
  · intro he
    rw [← he, mul_assoc, Units.mul_inv, mul_one]
    ring

def geometric (A l : S) : Rows := PowerSeries.mk fun n => A*l^n

theorem geometric_mul (A l : S) :
    geometric A l * (1-X*C l) = C A := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_C, coeff_C]
  cases n with
  | zero => simp [geometric, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_mul_X]
    simp [geometric,pow_succ,mul_assoc]

theorem Pole.expansion (p : Pole N U V W r l A E H B) (h : Renewal s N U V W) :
    F N U V W = geometric A l + rows B := by
  symm
  apply (renewal_iff h.w0 _).mpr
  have hw : 1 - rows W = (1-X*C l) * rows E := by
    have ht := congrArg rows p.factor
    simp only [map_sub, map_one, map_mul, M, rows_Z, rows_lift] at ht
    linear_combination -ht
  have hu := congrArg rows p.product
  simp only [map_mul, p.split, map_add, map_sub, M, map_one, rows_Z, rows_lift] at hu
  rw [hw, hu]
  linear_combination rows E * geometric_mul A l

def a (Y : Rows) (k n : ℕ) : R := coeff k (coeff n Y)
def stable (A l : S) (k n : ℕ) : R := coeff k (A*l^n)

theorem Pole.discrepancy (p : Pole N U V W r l A E H B) (h : Renewal s N U V W)
    (k n : ℕ) :
    a (F N U V W) k n - stable A l k n = (coeff k B).coeff n := by
  simp [a, stable, p.expansion h, geometric]

theorem Pole.stability (p : Pole N U V W r l A E H B) (h : Renewal s N U V W)
    (k n : ℕ) (hn : s*k+1 ≤ n) :
    a (F N U V W) k n = stable A l k n := by
  apply sub_eq_zero.mp
  rw [p.discrepancy h]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ((p.bounds h).2.2 k) hn)

/-! ## First energy and the binomial basis -/

structure UnitBlocks (U V W : T) : Prop where
  w1 : coeff 1 W = Polynomial.X^2 + Polynomial.C (4*u) * Polynomial.X^3
  u1 : coeff 1 U = Polynomial.C (2*u) * Polynomial.X^3
  v1 : coeff 1 V = Polynomial.C (2*u) * Polynomial.X^2

theorem Pole.unit (p : Pole N U V W r l A E H B) (h : Renewal s N U V W)
    (b : UnitBlocks U V W) :
    coeff 1 l = 1 + 4*u ∧ coeff 1 A = -2*(1+4*u) := by
  have hm : coeff 1 (M l) = Polynomial.C (coeff 1 l) * Polynomial.X := by
    simp [M, coeff_one_mul, Z, coeff_C, coeff_one]
  have hw := congrArg (coeff 1) p.factor
  rw [map_sub, coeff_one_mul, p.e0, M_zero p.l0, hm, b.w1] at hw
  simp only [coeff_one, one_ne_zero, ite_false, sub_zero, mul_one] at hw
  have hl : coeff 1 l = 1 + 4*u := by
    simpa using (congrArg (Polynomial.eval (1 : R)) hw).symm
  have he := congrArg (Polynomial.eval (1 : R)) (congrArg Polynomial.derivative hw)
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow, hl] at he
  have hH : constantCoeff H = Polynomial.X := by
    simpa [h.u0,h.v0,p.e0] using (congrArg constantCoeff p.product).symm
  have hD : constantCoeff (N-B) = 1 := by
    rw [p.split, map_add, map_mul, M_zero p.l0, cc_lift, p.a0, map_one] at hH
    apply mul_left_cancel₀ Xne
    linear_combination hH
  have huv := congrArg (coeff 1) p.product
  rw [coeff_one_mul, coeff_one_mul, h.u0,h.v0,hH,p.e0,b.u1,b.v1] at huv
  have hh := congrArg (coeff 1) p.split
  rw [map_add, coeff_one_mul, hm, hD, M_zero p.l0, coeff_lift, hl] at hh
  have hp := congrArg (Polynomial.eval (1 : R)) huv
  have hs := congrArg (Polynomial.eval (1 : R)) hh
  simp at hp hs
  refine ⟨hl, ?_⟩
  linear_combination -hp - hs + he

def basis (A l : S) (k j : ℕ) : R := coeff k (A*(l-1)^j)

theorem basis_vanish (hl : constantCoeff l = 1) (A : S) {k j : ℕ} (h : k < j) :
    basis A l k j = 0 := by
  have hd : X ∣ l-1 := X_dvd_iff.mpr (by simp [hl])
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd j) A) k h

theorem basis_top (ha : constantCoeff A = 1) (hl : constantCoeff l = 1) (k : ℕ) :
    basis A l k k = (coeff 1 l)^k := by
  obtain ⟨b,hb⟩ := X_dvd_iff.mpr (show constantCoeff (l-1) = 0 by simp [hl])
  have hc : coeff 1 l = constantCoeff b := by
    have ht := congrArg (coeff (0+1)) hb
    rw [map_sub, coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at ht
    simpa [coeff_one] using ht
  unfold basis
  rw [hb, mul_pow, mul_left_comm, show coeff k (X^k * (A*b^k)) = coeff 0 (A*b^k) by
    simpa only [zero_add] using coeff_X_pow_mul (A*b^k) k 0]
  simp [coeff_zero_eq_constantCoeff, ha, hc]

theorem binomial_basis (hl : constantCoeff l = 1) (A : S) (k n : ℕ) :
    stable A l k n = ∑ j ∈ range (k+1), (n.choose j : R) * basis A l k j := by
  have h : stable A l k n =
      ∑ j ∈ range (n+1), (n.choose j : R) * basis A l k j := by
    unfold stable
    rw [show l^n = ((l-1)+1)^n by rw [sub_add_cancel], add_pow]
    rw [Finset.mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    rw [one_pow, mul_one, ← mul_assoc, ← map_natCast (C (R := R)), coeff_mul_C, mul_comm]
    rfl
  rw [h]
  rcases le_total n k with hnk | hkn
  · apply Finset.sum_subset (range_mono (by omega))
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega), Nat.cast_zero, zero_mul]
  · symm
    apply Finset.sum_subset (range_mono (by omega))
    intro j _ hj
    rw [basis_vanish hl A (by simp at hj; omega), mul_zero]

/-- The integral numerator k! p_k, in the falling factorial basis. -/
def scaled (A l : S) (k : ℕ) : P :=
  ∑ j ∈ range (k+1), Polynomial.C (((k.factorial / j.factorial : ℕ) : R) * basis A l k j) *
    descPochhammer R j

theorem scaled_eval (hl : constantCoeff l = 1) (A : S) (k n : ℕ) :
    (scaled A l k).eval (n : R) = k.factorial * stable A l k n := by
  rw [scaled, Polynomial.eval_finsetSum, binomial_basis hl, Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simp at hj; omega
  have he := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hjk)
  have he' := congrArg (Nat.cast : ℕ → R) he
  rw [Nat.cast_mul] at he'
  rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  linear_combination basis A l k j * (n.choose j : R) * he'

theorem scaled_bound (A l : S) (k : ℕ) : (scaled A l k).natDegree ≤ k := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add, descPochhammer_natDegree]
  exact Nat.le_of_lt_succ (mem_range.mp hj)

theorem scaled_coeff (ha : constantCoeff A = 1) (hl : constantCoeff l = 1) (k : ℕ) :
    (scaled A l k).coeff k = (coeff 1 l)^k := by
  rw [scaled, Polynomial.finsetSum_coeff, sum_range_succ, sum_eq_zero]
  · have hmon := (monic_descPochhammer R k).coeff_natDegree
    rw [descPochhammer_natDegree] at hmon
    rw [zero_add, Polynomial.coeff_C_mul, basis_top ha hl, hmon,
      Nat.div_self (Nat.factorial_pos _), Nat.cast_one, one_mul, mul_one]
  · intro j hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    rwa [descPochhammer_natDegree, ← mem_range]

theorem scaled_degree (ha : constantCoeff A = 1) (hl : constantCoeff l = 1)
    (hne : coeff 1 l ≠ 0) (k : ℕ) :
    (scaled A l k).natDegree = k ∧ (scaled A l k).leadingCoeff = (coeff 1 l)^k := by
  have he := scaled_coeff ha hl k
  have hd := le_antisymm (scaled_bound A l k)
    (Polynomial.le_natDegree_of_ne_zero (he ▸ pow_ne_zero k hne :
      (scaled A l k).coeff k ≠ 0))
  exact ⟨hd, by rw [Polynomial.leadingCoeff,hd,he]⟩

abbrev RQ := Polynomial ℚ
def rat : R →+* RQ := Polynomial.mapRingHom (Int.castRingHom ℚ)

/-- The rational polynomial p_k in n, coefficients in ℚ[u]. -/
def poly (A l : S) (k : ℕ) : Polynomial RQ :=
  Polynomial.C (Polynomial.C (k.factorial : ℚ)⁻¹) * (scaled A l k).map rat

theorem poly_integral (A l : S) (k : ℕ) :
    (k.factorial : Polynomial RQ) * poly A l k = (scaled A l k).map rat := by
  rw [poly, ← mul_assoc, ← map_natCast (Polynomial.C (R := RQ)),
    ← map_natCast (Polynomial.C (R := ℚ)), ← map_mul, ← map_mul,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_ne_zero k)), map_one, map_one, one_mul]

theorem poly_eval (hl : constantCoeff l = 1) (A : S) (k n : ℕ) :
    (poly A l k).eval (n : RQ) = rat (stable A l k n) := by
  apply mul_left_cancel₀ (show (k.factorial : RQ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k)
  have he := congrArg (Polynomial.eval (n : RQ)) (poly_integral A l k)
  rw [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_map,
    ← map_natCast rat n, Polynomial.eval₂_at_apply, scaled_eval hl, map_mul, map_natCast,
    map_natCast] at he
  exact he

theorem poly_coeff (ha : constantCoeff A = 1) (hl : constantCoeff l = 1) (k : ℕ) :
    (poly A l k).coeff k = Polynomial.C (k.factorial : ℚ)⁻¹ * rat (coeff 1 l)^k := by
  rw [poly, Polynomial.coeff_C_mul, Polynomial.coeff_map, scaled_coeff ha hl, map_pow]

theorem poly_degree (ha : constantCoeff A = 1) (hl : constantCoeff l = 1)
    (hne : coeff 1 l ≠ 0) (k : ℕ) :
    (poly A l k).natDegree = k ∧ (poly A l k).leadingCoeff =
      Polynomial.C (k.factorial : ℚ)⁻¹ * rat (coeff 1 l)^k := by
  have hd : (poly A l k).natDegree ≤ k := by
    unfold poly
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_map_le.trans (scaled_bound A l k)
  have hne' : rat (coeff 1 l) ≠ 0 := by
    intro hz
    apply hne
    ext i
    have hi := congrArg (fun x : RQ => x.coeff i) hz
    simp [rat, Polynomial.coeff_map] at hi
    simpa using hi
  have he : (poly A l k).natDegree = k := by
    apply hd.antisymm
    apply Polynomial.le_natDegree_of_ne_zero
    rw [poly_coeff ha hl]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero
      (by exact_mod_cast Nat.factorial_ne_zero k))) (pow_ne_zero _ hne')
  exact ⟨he, by rw [Polynomial.leadingCoeff, he, poly_coeff ha hl]⟩

theorem c_ne : (1 + 4*u : R) ≠ 0 := by
  intro h
  have ht := congrArg (Polynomial.eval (0 : ℤ)) h
  simp [u] at ht

/-! ## The top diagonal and the sharp boundary -/

theorem diagonal_lift_one (s : ℕ) (a : S) : diagonal s 1 (liftQ a) = 0 := by
  apply PowerSeries.ext
  intro n
  simp [diagonal, Polynomial.coeff_C]

theorem diagonal_one (s : ℕ) : diagonal s 1 1 = 0 := by
  simpa using diagonal_lift_one s 1

theorem diagonal_Z (s : ℕ) : diagonal s 1 Z = 1 := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [diagonal, Z, coeff_one, coeff_C, hn]

theorem diagonal_M (hs : 0 < s) (hl : constantCoeff l = 1) : diagonal s 1 (M l) = 1 := by
  have ht : diagonal s 0 (liftQ l) = 1 := by
    apply PowerSeries.ext
    intro n
    by_cases hn : n = 0
    · simp [diagonal, hn, hl]
    · simp [diagonal, coeff_one, hn, Polynomial.coeff_C, hs.ne']
  rw [M, diagonal_sub, diagonal_one, sub_zero]
  exact (diagonal_mul (bound_Z s) (bound_lift s 0 l)).trans (by rw [diagonal_Z, ht, mul_one])

theorem Pole.diagonals (p : Pole N U V W r l A E H B) (h : Renewal s N U V W)
    (hs : 0 < s) :
    diagonal s 0 E = diagonal s 1 W ∧
    diagonal s 0 E * diagonal s 1 H = diagonal s 1 U * diagonal s 0 V ∧
    diagonal s 1 H = diagonal s 0 N - diagonal s 0 B := by
  obtain ⟨he,hh,hb⟩ := p.bounds h
  have hw := congrArg (diagonal s 1) p.factor
  have hu := congrArg (diagonal s 1) p.product
  have hv := congrArg (diagonal s 1) p.split
  have hplus (x y : T) : diagonal s 1 (x+y) = diagonal s 1 x + diagonal s 1 y := by
    apply PowerSeries.ext
    intro n
    simp [diagonal]
  rw [diagonal_sub, diagonal_one, sub_zero, diagonal_mul (bound_M s l) he,
    diagonal_M hs p.l0, one_mul] at hw
  rw [diagonal_mul h.ub h.vb, diagonal_mul he hh] at hu
  rw [hplus, diagonal_lift_one, add_zero, diagonal_mul (bound_M s l) (h.nb.sub hb),
    diagonal_M hs p.l0, one_mul, diagonal_sub] at hv
  exact ⟨hw.symm,hu.symm,hv⟩

def t (x : R) : S := X * C x

def tailSeries (b : ℕ) (x : R) : S :=
  PowerSeries.mk fun k => if k = 0 then 0 else (b : R)^(k-1)*x^k

theorem tail_eq (b : ℕ) (x : R) :
    tailSeries b x * (1-(b : S)*t x) = t x := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub, mul_one, mul_left_comm (tailSeries b x) (b : S), ← map_natCast (C (R := R)),
    map_sub, coeff_C_mul, t, ← mul_assoc, coeff_mul_C, coeff_mul_C]
  cases n with
  | zero => simp [tailSeries, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_mul_X]
    cases n with
    | zero => simp [tailSeries]
    | succ n => simp [tailSeries,coeff_X,pow_succ]; ring

theorem top_rational {f : T} (s d b c : ℕ) (x : R)
    (h0 : (constantCoeff f).coeff d = 1)
    (hc : ∀ k : ℕ, 1 ≤ k →
      (coeff k f).coeff (s*k+d) = (c : R)*(b : R)^(k-1)*x^k) :
    diagonal s d f * (1-(b : S)*t x) = 1-((b : S)-c)*t x := by
  have hx : diagonal s d f = 1+C (c : R)*tailSeries b x := by
    apply PowerSeries.ext
    intro k
    rw [map_add, coeff_C_mul, diagonal, coeff_mk, tailSeries, coeff_mk]
    by_cases hk : k = 0
    · simp [hk,h0]
    · rw [hc k (by omega)]
      simp [hk,coeff_one,mul_assoc]
  rw [hx, add_mul, one_mul, mul_assoc, tail_eq, map_natCast]
  ring

structure TopBlocks (N U V W : T) : Prop where
  n : ∀ k : ℕ, 1 ≤ k → (coeff k N).coeff (2*k) = 7^(k-1)*u^k
  u' : ∀ k : ℕ, 1 ≤ k → (coeff k U).coeff (2*k+1) = 2*7^(k-1)*u^k
  v : ∀ k : ℕ, 1 ≤ k → (coeff k V).coeff (2*k) = 2*7^(k-1)*u^k
  w : ∀ k : ℕ, 1 ≤ k → (coeff k W).coeff (2*k+1) = 4*7^(k-1)*u^k

private theorem denom_ne (b : ℕ) (x : R) : 1-(b : S)*t x ≠ 0 := by
  intro h
  have ht := congrArg constantCoeff h
  simp [t] at ht

structure MarkedTop (N U V E H B : T) : Prop where
  n : diagonal 2 0 N * (1-7*t u) = 1-6*t u
  u' : diagonal 2 1 U * (1-7*t u) = 1-5*t u
  v : diagonal 2 0 V * (1-7*t u) = 1-5*t u
  e : diagonal 2 0 E * (1-7*t u) = 1-3*t u
  h : diagonal 2 1 H * ((1-7*t u)*(1-3*t u)) = (1-5*t u)^2
  b : diagonal 2 0 B * (1-3*t u) = t u

theorem Pole.marked_top (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : TopBlocks N U V W) : MarkedTop N U V E H B := by
  obtain ⟨hew,huv,hhb⟩ := p.diagonals h (by decide)
  have hn := top_rational (f := N) 2 0 7 1 u (by simp [h.n0])
    (by intro k hk; simpa using b.n k hk)
  have hu := top_rational (f := U) 2 1 7 2 u (by simp [h.u0])
    (by intro k hk; simpa using b.u' k hk)
  have hv := top_rational (f := V) 2 0 7 2 u (by simp [h.v0])
    (by intro k hk; simpa using b.v k hk)
  have he := top_rational (f := W) 2 1 7 4 u (by simp [h.w0])
    (by intro k hk; simpa using b.w k hk)
  rw [← hew] at he
  norm_num at hn hu hv he
  have hh : diagonal 2 1 H * ((1-7*t u)*(1-3*t u)) = (1-5*t u)^2 := by
    rw [← he, pow_two]
    calc
      _ = (diagonal 2 0 E * diagonal 2 1 H) * (1-7*t u)^2 := by ring
      _ = (diagonal 2 1 U * (1-7*t u)) * (diagonal 2 0 V * (1-7*t u)) := by rw [huv]; ring
      _ = _ := by rw [hu, hv]
  refine ⟨hn,hu,hv,he,hh,?_⟩
  apply mul_right_cancel₀ (show (1-7*t u : S) ≠ 0 by simpa using denom_ne 7 u)
  rw [hhb] at hh
  linear_combination (1-3*t u)*hn - hh

theorem diagonal_formula {x : R} (hb : diagonal s 0 B * (1-3*t x) = t x)
    (k : ℕ) (hk : 1 ≤ k) :
    (coeff k B).coeff (s*k) = 3^(k-1)*x^k := by
  have he : diagonal s 0 B = tailSeries 3 x := by
    apply mul_right_cancel₀ (denom_ne 3 x)
    simpa [tail_eq] using hb.trans (by simpa using (tail_eq 3 x).symm :
      t x = tailSeries 3 x * (1-3*t x))
  simpa [diagonal, tailSeries, show k ≠ 0 by omega] using congrArg (coeff k) he

theorem Pole.sharp (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : TopBlocks N U V W) (k : ℕ) (hk : 1 ≤ k) :
    (coeff k B).coeff (2*k) = 3^(k-1)*u^k ∧
    a (F N U V W) k (2*k) - stable A l k (2*k) = 3^(k-1)*u^k := by
  rw [p.discrepancy h]
  exact ⟨diagonal_formula (p.marked_top h b).b k hk,diagonal_formula (p.marked_top h b).b k hk⟩

/-! ## Specialization to the identity bottom row -/

/-- Evaluation at u = 0, retaining the constant polynomials in the same ring. -/
def zeroU : R →+* R := Polynomial.C.comp (Polynomial.evalRingHom 0)
def specS : S →+* S := PowerSeries.map zeroU
def specT : T →+* T := PowerSeries.map (Polynomial.mapRingHom zeroU)

@[simp] theorem spec_cc (x : S) : constantCoeff (specS x) = zeroU (constantCoeff x) := by
  simp only [← coeff_zero_eq_constantCoeff, specS, coeff_map]

@[simp] theorem spec_ccT (f : T) :
    constantCoeff (specT f) = (constantCoeff f).map zeroU := by
  change constantCoeff (PowerSeries.map (Polynomial.mapRingHom zeroU) f) =
    Polynomial.mapRingHom zeroU (constantCoeff f)
  simp only [← coeff_zero_eq_constantCoeff, coeff_map]

@[simp] theorem spec_lift (x : S) : specT (liftQ x) = liftQ (specS x) := by
  apply PowerSeries.ext
  intro i
  rw [specT, coeff_map, coeff_lift, coeff_lift, specS, coeff_map]
  change (Polynomial.C (coeff i x)).map zeroU = _
  simp

@[simp] theorem spec_Z : specT Z = Z := by
  apply PowerSeries.ext
  intro i
  rw [specT, coeff_map]
  change (coeff i Z).map zeroU = _
  by_cases hi : i = 0 <;> simp [Z, coeff_C, hi]

@[simp] theorem spec_M (l : S) : specT (M l) = M (specS l) := by simp [M]

@[simp] theorem zeroU_u : zeroU u = 0 := by simp [zeroU, u]

theorem Pole.specialize (p : Pole N U V W r l A E H B) :
    Pole (specT N) (specT U) (specT V) (specT W)
      (specS r) (specS l) (specS A) (specT E) (specT H) (specT B) := by
  refine ⟨by simp [p.r0],by simp [p.l0],by rw [← map_mul,p.rl,map_one],
    by simp [p.e0],by simp [p.a0],?_,?_,?_⟩
  · simpa using congrArg specT p.factor
  · simpa using congrArg specT p.product
  · simpa using congrArg specT p.split

structure IdentityBlocks (N U V W : T) : Prop where
  n : N = 1
  u' : U = Z
  v : V = 1
  w0 : constantCoeff W = Polynomial.X
  wb : Bound 1 1 W
  w : ∀ k : ℕ, 1 ≤ k → (coeff k W).coeff (k+1) = 4^(k-1)

theorem IdentityBlocks.renewal (b : IdentityBlocks N U V W) : Renewal 1 N U V W := by
  rw [b.n,b.u',b.v]
  exact ⟨map_one _,cc_Z,map_one _,b.w0,bound_one _ _,bound_Z _,bound_one _ _,b.wb⟩

theorem Pole.identity_top (p : Pole N U V W r l A E H B) (b : IdentityBlocks N U V W) :
    diagonal 1 0 E * (1-4*t 1) = 1-3*t 1 ∧
    diagonal 1 1 H * (1-3*t 1) = 1-4*t 1 ∧
    diagonal 1 0 B * (1-3*t 1) = t 1 := by
  obtain ⟨hew,huv,hhb⟩ := p.diagonals b.renewal (by decide)
  have he := top_rational (f := W) 1 1 4 1 1 (by simp [b.w0])
    (by intro k hk; simpa using b.w k hk)
  rw [← hew] at he
  norm_num at he
  have ho : diagonal 1 0 1 = 1 := by
    apply PowerSeries.ext
    intro n
    by_cases hn : n = 0 <;> simp [diagonal,hn,coeff_one]
  rw [b.u',b.v,diagonal_Z,ho,one_mul] at huv
  rw [b.n,ho] at hhb
  have hh : diagonal 1 1 H * (1-3*t 1) = 1-4*t 1 := by
    rw [← he, ← mul_assoc, mul_comm (diagonal 1 1 H), huv, one_mul]
  refine ⟨he,hh,?_⟩
  rw [hhb] at hh
  linear_combination -hh

theorem Pole.identity_sharp (p : Pole N U V W r l A E H B) (b : IdentityBlocks N U V W)
    (k : ℕ) (hk : 1 ≤ k) :
    (coeff k B).coeff k = 3^(k-1) ∧
    a (F N U V W) k k - stable A l k k = 3^(k-1) := by
  have ht := diagonal_formula (p.identity_top b).2.2 k hk
  rw [p.discrepancy b.renewal]
  simp at ht
  exact ⟨ht,ht⟩

theorem rows_spec (f : T) : rows (specT f) = PowerSeries.map specS (rows f) := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro k
  rw [coeff_rows, coeff_map, specT, coeff_map, specS, coeff_map, coeff_rows]
  change ((coeff k f).map zeroU).coeff n = _
  rw [Polynomial.coeff_map]

theorem F_spec (h : constantCoeff W = Polynomial.X) (N U V : T) :
    F (specT N) (specT U) (specT V) (specT W) = PowerSeries.map specS (F N U V W) := by
  symm
  apply (renewal_iff (by simp [h]) _).mpr
  have ht := (renewal_iff (N := N) (U := U) (V := V) h _).mp rfl
  simpa only [rows_spec, map_mul, map_sub, map_one] using congrArg (PowerSeries.map specS) ht

theorem stable_spec (A l : S) (k n : ℕ) :
    stable (specS A) (specS l) k n = zeroU (stable A l k n) := by
  rw [stable, ← map_pow, ← map_mul, specS, coeff_map]
  rfl

theorem a_spec (h : constantCoeff W = Polynomial.X) (N U V : T) (k n : ℕ) :
    a (F (specT N) (specT U) (specT V) (specT W)) k n = zeroU (a (F N U V W) k n) := by
  rw [F_spec h, a, coeff_map, specS, coeff_map]
  rfl

theorem Pole.identity_degree (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : UnitBlocks U V W) (k : ℕ) :
    (poly (specS A) (specS l) k).natDegree = k ∧
    (poly (specS A) (specS l) k).leadingCoeff = Polynomial.C (k.factorial : ℚ)⁻¹ := by
  have hl : coeff 1 (specS l) = 1 := by
    simp [specS, coeff_map, (p.unit h b).1]
  simpa [hl] using poly_degree p.specialize.a0 p.specialize.l0 (by simp [hl]) k

theorem Pole.identity_stability (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : IdentityBlocks (specT N) (specT U) (specT V) (specT W)) (k n : ℕ) (hn : k+1 ≤ n) :
    (a (F N U V W) k n).eval 0 = (stable A l k n).eval 0 := by
  have ht := p.specialize.stability b.renewal k n (by simpa)
  rw [a_spec h.w0,stable_spec] at ht
  exact Polynomial.C_injective ht

theorem Pole.identity_boundary (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : IdentityBlocks (specT N) (specT U) (specT V) (specT W)) (k : ℕ) (hk : 1 ≤ k) :
    (a (F N U V W) k k).eval 0 - (stable A l k k).eval 0 = 3^(k-1) := by
  have ht := (p.specialize.identity_sharp b k hk).2
  rw [a_spec h.w0,stable_spec] at ht
  apply Polynomial.C_injective (R := ℤ)
  simpa [zeroU] using ht

/-! ## Integral formal cumulants -/

private theorem deriv_prod {D : Type} [CommRing D] (x y : PowerSeries D) :
    derivative (x*y) = x * derivative y + y * derivative x := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]

private theorem deriv_one {D : Type} [CommRing D] : derivative (1 : PowerSeries D) = 0 :=
  Derivation.map_one_eq_zero _

def dlog (x : S) := derivative x * x.invOfUnit 1

theorem dlog_mul_self {x : S} (hx : constantCoeff x = 1) : dlog x * x = derivative x := by
  rw [dlog, mul_assoc, mul_comm _ x, mul_invOfUnit _ 1 hx, mul_one]

theorem dlog_mul {x y : S} (hx : constantCoeff x = 1) (hy : constantCoeff y = 1) :
    dlog (x*y) = dlog x + dlog y := by
  have hxy : constantCoeff (x*y) = 1 := by simp [hx,hy]
  apply mul_right_cancel₀ (show x*y ≠ 0 by intro h; simp [h] at hxy)
  rw [dlog_mul_self hxy, deriv_prod]
  linear_combination -y * dlog_mul_self hx - x * dlog_mul_self hy

theorem dlog_pow {x : S} (hx : constantCoeff x = 1) (n : ℕ) :
    dlog (x^n) = n * dlog x := by
  induction n with
  | zero => simp [dlog]
  | succ n ih =>
    rw [pow_succ, dlog_mul (by simp [hx]) hx, ih, Nat.cast_succ]
    ring

theorem dlog_congr {x y : S} {k : ℕ} (hx : constantCoeff x = 1) (hy : constantCoeff y = 1)
    (he : ∀ i ≤ k+1, coeff i x = coeff i y) : coeff k (dlog x) = coeff k (dlog y) := by
  have h1 : X^(k+1) ∣ x-y := X_pow_dvd_iff.mpr fun i hi => by
    rw [map_sub, he i hi.le, sub_self]
  have h2 : X^(k+1) ∣ derivative x - derivative y := X_pow_dvd_iff.mpr fun i hi => by
    rw [map_sub, coeff_derivative, coeff_derivative, he (i+1) hi, sub_self]
  have h3 := dvd_sub h2 (dvd_mul_of_dvd_left h1 (dlog y))
  have h4 : derivative x - derivative y - (x-y)*dlog y = (dlog x-dlog y)*x := by
    linear_combination -dlog_mul_self hx + dlog_mul_self hy
  rw [h4] at h3
  have h5 := dvd_mul_of_dvd_left h3 (x.invOfUnit 1)
  rw [mul_assoc, mul_invOfUnit _ 1 hx, mul_one] at h5
  exact sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp h5 k (by omega))

def toQ : S →+* PowerSeries RQ := PowerSeries.map rat

theorem log_derivative {x : S} (hx : constantCoeff x = 1) :
    derivative (logOf (toQ x)) = toQ (dlog x) := by
  have hq : constantCoeff (toQ x) = 1 := by
    simp only [toQ, ← coeff_zero_eq_constantCoeff, coeff_map]
    rw [coeff_zero_eq_constantCoeff, hx, map_one]
  have hs : HasSubst (toQ x - 1) := HasSubst.of_constantCoeff_zero' (by simp [hq])
  have hu : subst (toQ x - 1) (derivative (PowerSeries.log RQ)) * toQ x = 1 := by
    have ht := congrArg (subst (toQ x - 1)) (derivative_log_mul_one_add_X (A := RQ))
    rw [subst_mul hs, subst_add hs, subst_X hs, ← coe_substAlgHom hs (R := RQ),
      map_one, add_sub_cancel, coe_substAlgHom hs] at ht
    exact ht
  have hm : derivative (toQ x) = toQ (derivative x) := by
    apply PowerSeries.ext
    intro n
    simp only [toQ, coeff_derivative, coeff_map, map_add, map_mul, map_natCast, map_one]
  apply mul_right_cancel₀ (show toQ x ≠ 0 by intro h; simp [h] at hq)
  rw [logOf_eq,derivative_subst hs, map_sub, deriv_one, sub_zero, hm,
    mul_comm _ (toQ (derivative x)), mul_assoc, hu, mul_one, ← map_mul, dlog_mul_self hx]

/-- The integer form of k! [q^k] log x. -/
def cumulant (x : S) (k : ℕ) : R := ((k-1).factorial : R) * coeff (k-1) (dlog x)

def logCoeff (x : S) (k : ℕ) : RQ := (k.factorial : RQ) * coeff k (logOf (toQ x))

theorem cumulant_integral {x : S} (hx : constantCoeff x = 1) (k : ℕ) (hk : 1 ≤ k) :
    rat (cumulant x k) = logCoeff x k := by
  cases k with
  | zero => omega
  | succ k =>
    have ht := congrArg (coeff k) (log_derivative hx)
    rw [coeff_derivative, toQ, coeff_map] at ht
    rw [cumulant, Nat.add_sub_cancel, map_mul, map_natCast, logCoeff, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, ← ht, toQ]
    ring

theorem Pole.cumulants (p : Pole N U V W r l A E H B) (h : Renewal s N U V W)
    (k n : ℕ) (hk : 1 ≤ k) (hn : s*k+1 ≤ n) :
    cumulant (coeff n (F N U V W)) k = cumulant A k + n * cumulant l k ∧
    logCoeff (coeff n (F N U V W)) k = logCoeff A k + n * logCoeff l k := by
  have he (i : ℕ) (hi : i ≤ k) : coeff i (coeff n (F N U V W)) = coeff i (A*l^n) :=
    p.stability h i n (by have := Nat.mul_le_mul_left s hi; omega)
  have hy : constantCoeff (A*l^n) = 1 := by simp [p.a0,p.l0]
  have hx : constantCoeff (coeff n (F N U V W)) = 1 := by
    simpa only [coeff_zero_eq_constantCoeff,hy] using he 0 (Nat.zero_le _)
  have hc : cumulant (coeff n (F N U V W)) k = cumulant A k + n * cumulant l k := by
    have ht := dlog_congr (k := k-1) hx hy (fun i hi => he i (by omega))
    rw [dlog_mul p.a0 (by simp [p.l0]),dlog_pow p.l0,map_add,
      ← map_natCast (C (R := R)),coeff_C_mul] at ht
    unfold cumulant
    rw [ht]
    ring
  refine ⟨hc,?_⟩
  rw [← cumulant_integral hx k hk, ← cumulant_integral p.a0 k hk,
    ← cumulant_integral p.l0 k hk,hc,map_add,map_mul,map_natCast]

/-! ## Real asymptotics at a fixed energy -/

open Asymptotics

def realEval (v : ℝ) : R →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) v

def coordinate (j : ℕ) : R →+ ℝ where
  toFun y := (y.coeff j : ℝ)
  map_zero' := by simp
  map_add' := by intros; simp

@[simp] theorem realEval_u (v : ℝ) : realEval v u = v := by
  change Polynomial.eval₂ _ _ Polynomial.X = _
  rw [Polynomial.eval₂_X]

@[simp] theorem coordinate_apply (j : ℕ) (x : R) : coordinate j x = (x.coeff j : ℝ) := rfl

/-- Lower powers of n, evaluated in reverse order at 1/n. -/
def lower (P₀ : P) (k : ℕ) (L : R →+ ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range k, L (P₀.coeff i) * x^(k-1-i)

theorem lower_tendsto (P₀ : P) (k : ℕ) (L : R →+ ℝ) :
    Tendsto (fun n : ℕ => lower P₀ k L (n : ℝ)⁻¹) atTop (𝓝 (lower P₀ k L 0)) := by
  have hc : Continuous (lower P₀ k L) := by unfold lower; fun_prop
  exact hc.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private theorem expand_eval (P₀ : P) (k n : ℕ) (L : R →+ ℝ)
    (hd : P₀.natDegree ≤ k) (hn : 0 < n) :
    L (P₀.eval (n : R)) =
      (L (P₀.coeff k) + (n : ℝ)⁻¹ * lower P₀ k L (n : ℝ)⁻¹) * (n : ℝ)^k := by
  have hnm (i : ℕ) : L (P₀.coeff i * (n : R)^i) = L (P₀.coeff i) * (n : ℝ)^i := by
    rw [mul_comm, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow, mul_comm]
  rw [Polynomial.eval_eq_sum_range' (n := k+1) (by omega), map_sum, sum_range_succ, hnm,
    add_mul, add_comm]
  congr 1
  rw [lower, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [hnm]
  have hi' := mem_range.mp hi
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpow : (n : ℝ)^k = (n : ℝ) * (n : ℝ)^(k-1-i) * (n : ℝ)^i := by
    rw [← pow_succ', ← pow_add, show k-1-i+1+i = k by omega]
  rw [hpow, inv_pow]
  field_simp

def normValue (Y : Rows) (k : ℕ) (L : R →+ ℝ) (n : ℕ) :=
  (k.factorial : ℝ) * L (a Y k n) / (n : ℝ)^k

theorem Pole.normalized (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : UnitBlocks U V W) (k : ℕ) (L : R →+ ℝ) (n : ℕ) (hn : 2*k+1 ≤ n) :
    normValue (F N U V W) k L n = L ((1+4*u)^k) +
      (n : ℝ)⁻¹ * lower (scaled A l k) k L (n : ℝ)⁻¹ := by
  have ht := expand_eval (scaled A l k) k n L (scaled_bound _ _ _) (by omega)
  rw [scaled_eval p.l0, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
    scaled_coeff p.a0 p.l0, (p.unit h b).1] at ht
  rw [normValue, p.stability h k n hn, ht, mul_div_cancel_right₀]
  have : 0 < n := by omega
  positivity

theorem Pole.normalized_limit (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : UnitBlocks U V W) (k : ℕ) (L : R →+ ℝ) :
    Tendsto (normValue (F N U V W) k L) atTop (𝓝 (L ((1+4*u)^k))) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := L ((1+4*u)^k))).add
    (ht.mul (lower_tendsto (scaled A l k) k L))
  simp only [zero_mul,add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (2*k+1)] with n hn
  exact (p.normalized h b k L n hn).symm

def probability (Y : Rows) (k j n : ℕ) : ℝ :=
  coordinate j (a Y k n) / realEval 1 (a Y k n)

/-- The real probability generating polynomial ((1+4u)/5)^k. -/
def binomialLaw (k : ℕ) : Polynomial ℝ :=
  ((1 + 4*Polynomial.X) * Polynomial.C (5 : ℝ)⁻¹)^k

theorem law_coeff (k j : ℕ) :
    (binomialLaw k).coeff j = coordinate j ((1+4*u)^k) / 5^k := by
  have he : ((1+4*u)^k).map (Int.castRingHom ℝ) = (1 + 4*Polynomial.X)^k := by
    simp [u]
  rw [binomialLaw, mul_pow, ← map_pow, Polynomial.coeff_mul_C, ← he, Polynomial.coeff_map,
    coordinate_apply, inv_pow, div_eq_mul_inv]
  rfl

private theorem prob_normalized (Y : Rows) (k j n : ℕ) (hn : 0 < n) :
    probability Y k j n =
    normValue Y k (coordinate j) n / normValue Y k (realEval 1).toAddMonoidHom n := by
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hx : (n : ℝ)^k ≠ 0 := by positivity
  simp only [probability, normValue, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
  rw [div_div_div_cancel_right₀ hx, mul_div_mul_left _ _ hf]

theorem Pole.binomial (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : UnitBlocks U V W) (k j : ℕ) :
    Tendsto (probability (F N U V W) k j) atTop (𝓝 ((binomialLaw k).coeff j)) ∧
    (fun n : ℕ => probability (F N U V W) k j n - (binomialLaw k).coeff j)
      =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹) := by
  let L := coordinate j
  let D := (realEval 1).toAddMonoidHom
  let Y := F N U V W
  let P₀ := scaled A l k
  let c := L ((1+4*u)^k)
  have hd : D ((1+4*u)^k) = 5^k := by
    change realEval 1 _ = _
    norm_num [map_ofNat]
  have h5 : (5 : ℝ)^k ≠ 0 := by positivity
  have ht : Tendsto (normValue Y k D) atTop (𝓝 (5^k)) := by
    rw [← hd]
    exact p.normalized_limit h b k D
  rw [law_coeff]
  constructor
  · apply ((p.normalized_limit h b k L).div ht h5).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (prob_normalized Y k j n hn).symm
  · have hz := ht.eventually (isOpen_ne.mem_nhds h5)
    let G := fun n : ℕ => (lower P₀ k L (n : ℝ)⁻¹ * 5^k - c * lower P₀ k D (n : ℝ)⁻¹) /
      (normValue Y k D n * 5^k)
    have hg : Tendsto G atTop (𝓝 ((lower P₀ k L 0 * 5^k - c * lower P₀ k D 0) / (5^k*5^k))) :=
      (((lower_tendsto P₀ k L).mul_const _).sub
        ((lower_tendsto P₀ k D).const_mul c)).div (ht.mul_const _) (mul_ne_zero h5 h5)
    have ho := (hg.isBigO_one ℝ).mul (isBigO_refl (fun n : ℕ => (n : ℝ)⁻¹) atTop)
    apply ho.congr' _ (by simp)
    filter_upwards [eventually_ge_atTop (2*k+1),hz] with n hn hne
    change normValue Y k D n ≠ 0 at hne
    change G n * (n : ℝ)⁻¹ = probability Y k j n - c/5^k
    rw [prob_normalized _ _ _ _ (by omega)]
    change _ = normValue Y k L n / normValue Y k D n - _
    unfold G
    rw [div_mul_eq_mul_div, div_sub_div _ _ hne h5]
    congr 1
    have hL : normValue Y k L n = c + (n : ℝ)⁻¹ * lower P₀ k L (n : ℝ)⁻¹ :=
      p.normalized h b k L n hn
    have hD : normValue Y k D n = 5^k + (n : ℝ)⁻¹ * lower P₀ k D (n : ℝ)⁻¹ :=
      (p.normalized h b k D n hn).trans (by rw [hd])
    rw [hL, hD]
    ring

/-- A common finite support, independent of the number of colors after stability. -/
theorem Pole.finite_support (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : UnitBlocks U V W) (k : ℕ) :
    ∃ J : ℕ, ∀ n ≥ 2*k+1, ∀ j ≥ J,
      (a (F N U V W) k n).coeff j = 0 ∧ (binomialLaw k).coeff j = 0 := by
  let d := fun i => ((scaled A l k).coeff i).natDegree
  let J := (∑ i ∈ range (k+1), d i) + 1
  refine ⟨J,?_⟩
  intro n hn j hj
  have hz (i : ℕ) (hi : i ≤ k) : ((scaled A l k).coeff i).coeff j = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (show d i < j from
      lt_of_lt_of_le (Nat.lt_succ_of_le (single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_of_le hi)))) hj)
  have hc : coordinate j ((1+4*u)^k) = 0 := by
    rw [← (p.unit h b).1, ← scaled_coeff p.a0 p.l0, coordinate_apply, hz k le_rfl, Int.cast_zero]
  have hl : lower (scaled A l k) k (coordinate j) (n : ℝ)⁻¹ = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [coordinate_apply,hz i (mem_range.mp hi).le,Int.cast_zero,zero_mul]
  have ht := p.normalized h b k (coordinate j) n hn
  rw [hc,hl,mul_zero,add_zero,normValue,coordinate_apply] at ht
  have hn' : 0 < n := by omega
  have hd : (n : ℝ)^k ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have ha := (mul_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right hd)).resolve_left hf
  exact ⟨by exact_mod_cast ha, by rw [law_coeff,hc,zero_div]⟩

/-- A single O(1/n) bound works simultaneously for every coefficient. -/
theorem Pole.binomial_uniform (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : UnitBlocks U V W) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      |probability (F N U V W) k j n - (binomialLaw k).coeff j| ≤ c / n := by
  obtain ⟨J,hJ⟩ := p.finite_support h b k
  choose C' hC using fun j => isBigO_iff.mp (p.binomial h b k j).2
  let c := ∑ j ∈ range J, |C' j|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨c,hc,?_⟩
  have hall : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range J,
      ‖probability (F N U V W) k j n - (binomialLaw k).coeff j‖ ≤ C' j * ‖(n : ℝ)⁻¹‖ :=
    (Finset.eventually_all _).mpr fun j _ => hC j
  filter_upwards [hall, eventually_ge_atTop (2*k+1)] with n hn hn'
  intro j
  by_cases hj : j ∈ range J
  · have he := hn j hj
    have hjc : C' j ≤ c := (le_abs_self _).trans
      (single_le_sum (f := fun i => |C' i|) (fun _ _ => abs_nonneg _) hj)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_inv,abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)] at he
    rw [div_eq_mul_inv]
    exact he.trans (mul_le_mul_of_nonneg_right hjc (by positivity))
  · obtain ⟨hx,hy⟩ := hJ n hn' j (by simpa using hj)
    rw [probability,coordinate_apply,hx,Int.cast_zero,zero_div,hy,sub_zero,abs_zero]
    positivity

/-! ## Strict log-concavity at each fixed positive index -/

theorem Pole.real_limit (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : UnitBlocks U V W) (k : ℕ) (v : ℝ) :
    Tendsto (fun n : ℕ => realEval v (a (F N U V W) k n) / (n : ℝ)^k) atTop
      (𝓝 ((1+4*v)^k / (k.factorial : ℝ))) := by
  have ht := (p.normalized_limit h b k (realEval v).toAddMonoidHom).div_const (k.factorial : ℝ)
  have he : (realEval v).toAddMonoidHom ((1+4*u)^k) = (1+4*v)^k := by
    change realEval v _ = _
    simp [map_ofNat]
  rw [he] at ht
  apply ht.congr'
  filter_upwards with n
  change (k.factorial : ℝ) * realEval v _ / _ / _ = _
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]

private theorem strict_leading (x : ℝ) (hx : 0 < x) (j : ℕ) :
    x^j / j.factorial * (x^(j+2) / (j+2).factorial) <
    (x^(j+1) / (j+1).factorial)^2 := by
  rw [div_mul_div_comm,div_pow,← pow_add,← pow_mul,show j+(j+2) = (j+1)*2 by omega]
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  rw [Nat.factorial_succ (j+1), Nat.factorial_succ j]
  push_cast
  have hpos : 0 < ((j : ℝ)+1) * (j.factorial : ℝ)^2 := by positivity
  nlinarith only [hpos]

theorem Pole.log_concavity (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : UnitBlocks U V W) (k : ℕ) (hk : 1 ≤ k) (v : ℝ) (hv : 0 ≤ v) :
    ∀ᶠ n : ℕ in atTop, realEval v (a (F N U V W) (k-1) n) *
      realEval v (a (F N U V W) (k+1) n) < realEval v (a (F N U V W) k n)^2 := by
  cases k with
  | zero => omega
  | succ j =>
    have ht := ((p.real_limit h b j v).mul (p.real_limit h b (j+2) v)).eventually_lt
      ((p.real_limit h b (j+1) v).pow 2) (strict_leading _ (by positivity) j)
    filter_upwards [ht, eventually_gt_atTop 0] with n hn hn'
    simp only [div_mul_div_comm,div_pow,← pow_add,← pow_mul,
      show j+(j+2) = (j+1)*2 by omega] at hn
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (n : ℝ)^((j+1)*2))).mp hn

/-! ## Assembly interface for length-indexed, polynomial-in-energy inputs

In this section only, the input type T is read as R[q][[z]]. The result of
`pack` is in R[z][[q]]. The support hypotheses ensure no truncation loss.
-/

namespace Bridge

def slice (f : T) (k n : ℕ) : R := (coeff n f).coeff k

def pack (s d : ℕ) (f : T) : T := PowerSeries.mk fun k =>
  ∑ i ∈ range (s*k+d+1), Polynomial.monomial i (slice f k i)

def includeRows : T →+* Rows := PowerSeries.map Polynomial.coeToPowerSeries.ringHom

theorem pack_coeff (s d : ℕ) (f : T) (k n : ℕ) :
    (coeff k (pack s d f)).coeff n = if n ≤ s*k+d then slice f k n else 0 := by
  rw [pack, coeff_mk, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial, Nat.lt_succ_iff]

theorem pack_bound (s d : ℕ) (f : T) : Bound s d (pack s d f) := by
  intro k
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [pack_coeff, ite_eq_right (not_le.mpr hn)]

theorem rows_pack (h : ∀ k n, s*k+d < n → slice f k n = 0) :
    rows (pack s d f) = includeRows f := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro k
  rw [coeff_rows,pack_coeff,includeRows,coeff_map,
    Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe]
  split
  · rfl
  · exact (h k n (by omega)).symm

theorem pack_zero {f : T} {d : ℕ} (p₀ : P) (hp : p₀.natDegree ≤ d)
    (h : ∀ n, slice f 0 n = p₀.coeff n) : constantCoeff (pack 2 d f) = p₀ := by
  apply Polynomial.ext
  intro n
  rw [← coeff_zero_eq_constantCoeff, pack_coeff, h]
  split
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Matches the zero-energy and length-support statements of the cut decomposition. -/
theorem of_slices {Y N U V W : T} (hy : (Y-N)*(1-W) = U*V)
    (hz : ∀ n, slice N 0 n = (if n = 0 then 1 else 0) ∧
      slice U 0 n = (if n = 1 then 1 else 0) ∧
      slice V 0 n = (if n = 0 then 1 else 0) ∧ slice W 0 n = (if n = 1 then 1 else 0))
    (hd : ∀ k n, (2*k < n → slice N k n = 0 ∧ slice V k n = 0) ∧
      (2*k+1 < n → slice U k n = 0 ∧ slice W k n = 0)) :
    Renewal 2 (pack 2 0 N) (pack 2 1 U) (pack 2 0 V) (pack 2 1 W) ∧
    ∀ k n, a (F (pack 2 0 N) (pack 2 1 U) (pack 2 0 V) (pack 2 1 W)) k n = slice Y k n := by
  have hw : constantCoeff (pack 2 1 W) = Polynomial.X := pack_zero _ (by simp)
    (fun n => by simpa [Polynomial.coeff_X, eq_comm] using (hz n).2.2.2)
  refine ⟨⟨pack_zero _ (by simp) (fun n => by simpa [Polynomial.coeff_one] using (hz n).1),
    pack_zero _ (by simp) (fun n => by simpa [Polynomial.coeff_X,eq_comm] using (hz n).2.1),
    pack_zero _ (by simp) (fun n => by simpa [Polynomial.coeff_one] using (hz n).2.2.1),
    hw,pack_bound _ _ _, pack_bound _ _ _,pack_bound _ _ _,pack_bound _ _ _⟩,?_⟩
  have he : includeRows Y = F (pack 2 0 N) (pack 2 1 U) (pack 2 0 V) (pack 2 1 W) := by
    apply (renewal_iff hw _).mpr
    rw [rows_pack (fun k n hn => ((hd k n).1 hn).1),
      rows_pack (fun k n hn => ((hd k n).2 hn).2),
      rows_pack (fun k n hn => ((hd k n).2 hn).1),
      rows_pack (fun k n hn => ((hd k n).1 hn).2)]
    simpa only [map_mul,map_sub,map_one] using congrArg includeRows hy
  intro k n
  rw [← he, a, includeRows, coeff_map, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeff_coe]
  rfl

theorem top_of_slices {N U V W : T}
    (ht : ∀ k : ℕ, 1 ≤ k →
      slice N k (2*k) = 7^(k-1)*u^k ∧ slice U k (2*k+1) = 2*7^(k-1)*u^k ∧
      slice V k (2*k) = 2*7^(k-1)*u^k ∧ slice W k (2*k+1) = 4*7^(k-1)*u^k) :
    TopBlocks (pack 2 0 N) (pack 2 1 U) (pack 2 0 V) (pack 2 1 W) := by
  constructor <;> intro k hk <;> simp [pack_coeff, (ht k hk).1, (ht k hk).2.1,
    (ht k hk).2.2.1, (ht k hk).2.2.2]

theorem unit_of_slices {U V W : T}
    (hw : ∀ n, slice W 1 n = (Polynomial.X^2 + Polynomial.C (4*u) * Polynomial.X^3).coeff n)
    (hu : ∀ n, slice U 1 n = (Polynomial.C (2*u) * Polynomial.X^3).coeff n)
    (hv : ∀ n, slice V 1 n = (Polynomial.C (2*u) * Polynomial.X^2).coeff n)
    (hd : ∀ n, (2 < n → slice V 1 n = 0) ∧ (3 < n → slice U 1 n = 0 ∧ slice W 1 n = 0)) :
    UnitBlocks (pack 2 1 U) (pack 2 0 V) (pack 2 1 W) := by
  constructor
  · apply Polynomial.ext
    intro n
    rw [pack_coeff,← hw]
    split
    · rfl
    · exact ((hd n).2 (by omega)).2.symm
  · apply Polynomial.ext
    intro n
    rw [pack_coeff,← hu]
    split
    · rfl
    · exact ((hd n).2 (by omega)).1.symm
  · apply Polynomial.ext
    intro n
    rw [pack_coeff,← hv]
    split
    · rfl
    · exact ((hd n).1 (by omega)).symm

theorem spec_pack (d : ℕ) (f : T) (k n : ℕ) :
    (coeff k (specT (pack 2 d f))).coeff n =
      if n ≤ 2*k+d then Polynomial.C ((slice f k n).eval 0) else 0 := by
  rw [specT,coeff_map]
  change ((coeff k (pack 2 d f)).map zeroU).coeff n = _
  rw [Polynomial.coeff_map,pack_coeff]
  split <;> simp [zeroU]

theorem identity_of_slices {N U V W : T}
    (hr : Renewal 2 (pack 2 0 N) (pack 2 1 U) (pack 2 0 V) (pack 2 1 W))
    (hi : ∀ k n, (slice N k n).eval 0 = (if k = 0 ∧ n = 0 then 1 else 0) ∧
      (slice U k n).eval 0 = (if k = 0 ∧ n = 1 then 1 else 0) ∧
      (slice V k n).eval 0 = (if k = 0 ∧ n = 0 then 1 else 0) ∧
      (k+1 < n → (slice W k n).eval 0 = 0))
    (ht : ∀ k : ℕ, 1 ≤ k → (slice W k (k+1)).eval 0 = 4^(k-1)) :
    IdentityBlocks (specT (pack 2 0 N)) (specT (pack 2 1 U))
      (specT (pack 2 0 V)) (specT (pack 2 1 W)) := by
  refine ⟨?_,?_,?_,by simp [hr.w0],?_,?_⟩
  · apply PowerSeries.ext
    intro k
    ext n
    rw [spec_pack, (hi k n).1]
    by_cases hk : k = 0 <;> by_cases hn : n = 0 <;>
      simp [hk,hn,coeff_one,Polynomial.coeff_one]
  · apply PowerSeries.ext
    intro k
    ext n
    rw [spec_pack, (hi k n).2.1]
    by_cases hk : k = 0 <;> by_cases hn : n = 1 <;>
      simp [hk,hn,Z,coeff_C,Polynomial.coeff_X,eq_comm]
  · apply PowerSeries.ext
    intro k
    ext n
    rw [spec_pack, (hi k n).2.2.1]
    by_cases hk : k = 0 <;> by_cases hn : n = 0 <;>
      simp [hk,hn,coeff_one,Polynomial.coeff_one]
  · intro k
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [spec_pack, (hi k n).2.2.2 (by omega)]
    simp
  · intro k hk
    rw [spec_pack, ite_eq_left (by omega), ht k hk]
    simp

end Bridge

/-! ## Explicit interpretations and exports -/

theorem atRoot_C (hr : constantCoeff r = 1) (p : P) :
    atRoot r hr (C p) = p.eval₂ C r := by
  have hz : atRoot r hr (C Polynomial.X) = r := atRoot_Z _ _
  induction p using Polynomial.induction_on with
  | C a =>
    have he : C (Polynomial.C a) = liftQ (C a) := by
      apply PowerSeries.ext
      intro n
      by_cases hn : n = 0 <;> simp [hn,coeff_C]
    rw [he,atRoot_lift,Polynomial.eval₂_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,Polynomial.eval₂_add]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, ih, hz]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X]

/-- In degree k this is ordinary polynomial substitution in the first k+1
energy slices, discarding higher energies. -/
theorem atRoot_coeff (hr : constantCoeff r = 1) (f : T) (k : ℕ) :
    coeff k (atRoot r hr f) =
      ∑ i ∈ range (k+1), coeff (k-i) ((coeff i f).eval₂ C r) := by
  let g := ∑ i ∈ range (k+1), C (coeff i f) * X^i
  have hg : X^(k+1) ∣ f-g := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    rw [map_sub, sub_eq_zero]
    unfold g
    rw [map_sum, sum_eq_single_of_mem n (mem_range.mpr hn)]
    · simp [coeff_mul_X_pow',coeff_C]
    · intro i _ hne
      rw [coeff_mul_X_pow', coeff_C]
      split_ifs <;> first | rfl | omega
  have hx : atRoot r hr X = X := by
    have he : (X : T) = liftQ X := by
      apply PowerSeries.ext
      intro n
      by_cases hn : n = 1 <;> simp [coeff_X,hn]
    rw [he,atRoot_lift]
  have ht := map_dvd (atRoot r hr) hg
  rw [map_pow,hx,map_sub] at ht
  have he := X_pow_dvd_iff.mp ht k (by omega)
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  unfold g
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_mul, map_pow, hx, atRoot_C, coeff_mul_X_pow', ite_eq_left (by simp at hi; omega)]

def IsRoot (W : T) (r : S) : Prop := ∃ hr : constantCoeff r = 1, atRoot r hr W = 1

theorem root_exists_unique (h : Renewal s N U V W) : ∃! r, IsRoot W r := by
  obtain ⟨r,l,A,E,H,B,p⟩ := formal_pole h
  refine ⟨r,⟨p.r0,p.root⟩,?_⟩
  rintro x ⟨hx,hw⟩
  exact p.unique x hx hw

theorem Pole.pole_formula (p : Pole N U V W r l A E H B) (h : Renewal s N U V W) :
    F N U V W = C A * Ring.inverse (1-X*C l) + rows B := by
  have hu : IsUnit (1-X*C l : Rows) := isUnit_iff_constantCoeff.mpr (by simp)
  obtain ⟨w,hw⟩ := hu
  rw [p.expansion h, ← geometric_mul A l, ← hw, Ring.inverse_unit, mul_assoc,
    Units.mul_inv,mul_one]

theorem Pole.marked_degree (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : UnitBlocks U V W) (k : ℕ) :
    (poly A l k).natDegree = k ∧ (poly A l k).leadingCoeff =
      Polynomial.C (k.factorial : ℚ)⁻¹ * (1+4*Polynomial.X)^k := by
  have hl := (p.unit h b).1
  have hc : rat (coeff 1 l) = 1+4*Polynomial.X := by simp [hl,rat,u]
  rw [← hc]
  exact poly_degree p.a0 p.l0 (hl ▸ c_ne) k

theorem Pole.identity_cumulants (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : IdentityBlocks (specT N) (specT U) (specT V) (specT W))
    (k n : ℕ) (hk : 1 ≤ k) (hn : k+1 ≤ n) :
    let y := specS (coeff n (F N U V W))
    cumulant y k = cumulant (specS A) k + n * cumulant (specS l) k ∧
    logCoeff y k = logCoeff (specS A) k + n * logCoeff (specS l) k := by
  have ht := p.specialize.cumulants b.renewal k n hk (by simpa)
  rwa [F_spec h.w0,coeff_map] at ht

theorem Pole.denominator_positive (p : Pole N U V W r l A E H B) (h : Renewal 2 N U V W)
    (b : UnitBlocks U V W) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 < realEval 1 (a (F N U V W) k n) := by
  have ht := (p.real_limit h b k 1).eventually (lt_mem_nhds (by positivity : (0:ℝ) < _))
  filter_upwards [ht,eventually_gt_atTop 0] with n hn hn'
  simpa using (lt_div_iff₀ (by positivity : 0 < (n : ℝ)^k)).mp hn

/-- Consequences of the energy-one counts, with no maximal-block hypothesis. -/
structure MarkedLaws (Y : Rows) (A l : S) : Prop where
  first : coeff 1 l = 1+4*u ∧ coeff 1 A = -2*(1+4*u)
  degree : ∀ k, (poly A l k).natDegree = k ∧ (poly A l k).leadingCoeff =
    Polynomial.C (k.factorial : ℚ)⁻¹ * (1+4*Polynomial.X)^k
  degree_at_zero : ∀ k, (poly (specS A) (specS l) k).natDegree = k ∧
    (poly (specS A) (specS l) k).leadingCoeff = Polynomial.C (k.factorial : ℚ)⁻¹
  positive : ∀ k, ∀ᶠ n in atTop, 0 < realEval 1 (a Y k n)
  limit : ∀ k j, Tendsto (probability Y k j) atTop (𝓝 ((binomialLaw k).coeff j)) ∧
    (fun n : ℕ => probability Y k j n - (binomialLaw k).coeff j)
      =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹)
  uniform : ∀ k, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
    |probability Y k j n - (binomialLaw k).coeff j| ≤ c / n
  strict : ∀ k : ℕ, 1 ≤ k → ∀ v : ℝ, 0 ≤ v → ∀ᶠ n in atTop,
    realEval v (a Y (k-1) n) * realEval v (a Y (k+1) n) < realEval v (a Y k n)^2

/-- Consequences of the slope-one bounds on specialized blocks. -/
structure IdentityLaws (Y : Rows) (A l : S) (E H B : T) : Prop where
  bound : Bound 1 0 (specT B)
  top : diagonal 1 0 (specT E) * (1-4*t 1) = 1-3*t 1 ∧
    diagonal 1 1 (specT H) * (1-3*t 1) = 1-4*t 1 ∧
    diagonal 1 0 (specT B) * (1-3*t 1) = t 1
  stability : ∀ k n, k+1 ≤ n → (a Y k n).eval 0 = (stable A l k n).eval 0
  sharp : ∀ k : ℕ, 1 ≤ k → (a Y k k).eval 0 - (stable A l k k).eval 0 = 3^(k-1)
  cumulants : ∀ k n : ℕ, 1 ≤ k → k+1 ≤ n →
    let y := specS (coeff n Y)
    cumulant y k = cumulant (specS A) k + n * cumulant (specS l) k ∧
    logCoeff y k = logCoeff (specS A) k + n * logCoeff (specS l) k

/-- Data common to all orders, with the three combinatorial inputs independent.
The pole and polynomial identities themselves use just `Renewal`. -/
structure Laws (N U V W : T) (r l A : S) (E H B : T) : Prop where
  pole : Pole N U V W r l A E H B
  root : atRoot r pole.r0 W = 1
  unique : ∀ x (hx : constantCoeff x = 1), atRoot x hx W = 1 → x = r
  residue : let v := atRoot r pole.r0
            constantCoeff (r * v (dz W)) = 1 ∧
            A = v U * v V * (r * v (dz W)).invOfUnit 1
  expansion : F N U V W = C A * Ring.inverse (1-X*C l) + rows B
  bound : Bound 2 0 B
  basis_formula : ∀ k n, stable A l k n =
    ∑ j ∈ range (k+1), (n.choose j : R) * basis A l k j
  evaluation : ∀ k n : ℕ, (poly A l k).eval (n : RQ) = rat (stable A l k n)
  integral : ∀ k, (k.factorial : Polynomial RQ) * poly A l k = (scaled A l k).map rat
  leading : ∀ k, (scaled A l k).natDegree ≤ k ∧ (scaled A l k).coeff k = (coeff 1 l)^k
  degree : coeff 1 l ≠ 0 → ∀ k, (poly A l k).natDegree = k ∧
    (poly A l k).leadingCoeff = Polynomial.C (k.factorial : ℚ)⁻¹ * rat (coeff 1 l)^k
  stability : ∀ k n, 2*k+1 ≤ n → a (F N U V W) k n = stable A l k n
  log_integral : ∀ k : ℕ, 1 ≤ k → rat (cumulant A k) = logCoeff A k ∧
    rat (cumulant l k) = logCoeff l k
  cumulants : ∀ k n : ℕ, 1 ≤ k → 2*k+1 ≤ n →
    cumulant (coeff n (F N U V W)) k = cumulant A k + n * cumulant l k ∧
    logCoeff (coeff n (F N U V W)) k = logCoeff A k + n * logCoeff l k
  marked : UnitBlocks U V W → MarkedLaws (F N U V W) A l
  boundary : TopBlocks N U V W → MarkedTop N U V E H B ∧ ∀ k : ℕ, 1 ≤ k →
    (coeff k B).coeff (2*k) = 3^(k-1)*u^k ∧
    a (F N U V W) k (2*k) - stable A l k (2*k) = 3^(k-1)*u^k
  identity : IdentityBlocks (specT N) (specT U) (specT V) (specT W) →
    IdentityLaws (F N U V W) A l E H B

/-- Sections 4–7. All conclusions refer to one and the same choice of series. -/
theorem tc_a2_main (h : Renewal 2 N U V W) : ∃ r l A E H B, Laws N U V W r l A E H B := by
  obtain ⟨r,l,A,E,H,B,p⟩ := formal_pole h
  refine ⟨r,l,A,E,H,B, p,p.root,p.unique,⟨p.residue.1,p.residue_formula⟩,
    p.pole_formula h,(p.bounds h).2.2,binomial_basis p.l0 A,poly_eval p.l0 A,
    poly_integral A l,fun k => ⟨scaled_bound _ _ _,scaled_coeff p.a0 p.l0 k⟩,
    poly_degree p.a0 p.l0,p.stability h,
    fun k hk => ⟨cumulant_integral p.a0 k hk,cumulant_integral p.l0 k hk⟩,
    p.cumulants h,?_,fun b => ⟨p.marked_top h b,p.sharp h b⟩,?_⟩
  · intro b
    exact ⟨p.unit h b,p.marked_degree h b,p.identity_degree h b,p.denominator_positive h b,
      p.binomial h b,p.binomial_uniform h b,p.log_concavity h b⟩
  · intro b
    exact ⟨(p.specialize.bounds b.renewal).2.2,p.specialize.identity_top b,
      p.identity_stability h b,p.identity_boundary h b,p.identity_cumulants h b⟩

end Proofs.TriangleCoefficientStability.TC_A2
