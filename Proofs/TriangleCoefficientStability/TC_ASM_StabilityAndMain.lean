import Proofs.TriangleCoefficientStability.TC_A1_OrbitsAndRenewal
import Proofs.TriangleCoefficientStability.TC_A2_FormalPoleAndLaws

/-!
# Fixed-energy laws for interlacing triangles

All coefficients below refer to the orbit polynomial. The spatial argument uses a
grid coupling. Reserving three positions per unit block makes even tied grid
samples legal. Remembering the sorting permutation gives an injection, and the
leading term of the total count bounds everything missed by this construction.
-/

noncomputable section
namespace Proofs.TriangleCoefficientStability.TC_ASM

open Finset Filter Asymptotics TC_A2
open scoped Classical Topology

set_option maxHeartbeats 1000000

abbrev N := Bridge.pack 2 0 TC_A1.N
abbrev U := Bridge.pack 2 1 TC_A1.U
abbrev V := Bridge.pack 2 0 TC_A1.V
abbrev W := Bridge.pack 2 1 TC_A1.W
abbrev Y := F N U V W

theorem bridge : Renewal 2 N U V W ∧ ∀ k n, a Y k n = TC_A1.a n k := by
  have h := Bridge.of_slices TC_A1.renewal.2 TC_A1.zero_terms TC_A1.degrees
  exact ⟨h.1, fun k n => (h.2 k n).trans (TC_A1.coeff_F n k)⟩

theorem units : UnitBlocks U V W :=
  Bridge.unit_of_slices (fun n => (TC_A1.tc_a1_main.unit n).1)
    (fun n => (TC_A1.tc_a1_main.unit n).2.1) (fun n => (TC_A1.tc_a1_main.unit n).2.2)
    (fun n => ⟨fun h => ((TC_A1.degrees 1 n).1 h).2, (TC_A1.degrees 1 n).2⟩)

theorem tops : TopBlocks N U V W := Bridge.top_of_slices TC_A1.tc_a1_main.top

theorem identityBlocks : IdentityBlocks (specT N) (specT U) (specT V) (specT W) :=
  Bridge.identity_of_slices bridge.1 TC_A1.tc_a1_main.identity TC_A1.tc_a1_main.identityTop

theorem row (n : ℕ) : PowerSeries.coeff n Y = (TC_A1.P n : S) := by
  apply PowerSeries.ext
  intro k
  rw [Polynomial.coeff_coe]
  exact bridge.2 k n

/-- One common pole and residue for every conclusion, including specialization. -/
structure Solution where
  r : S
  l : S
  A : S
  E : T
  H : T
  B : T
  laws : Laws N U V W r l A E H B

def solution : Solution := Classical.choice (by
  obtain ⟨r,l,A,E,H,B,h⟩ := tc_a2_main bridge.1
  exact ⟨⟨r,l,A,E,H,B,h⟩⟩)

abbrev A := solution.A
abbrev lam := solution.l

structure Stability : Prop where
  constants : PowerSeries.constantCoeff A = 1 ∧ PowerSeries.constantCoeff lam = 1
  evaluation : ∀ k n : ℕ, (poly A lam k).eval (n : RQ) = rat (stable A lam k n)
  integral : ∀ k, (k.factorial : Polynomial RQ) * poly A lam k = (scaled A lam k).map rat
  degree : ∀ k, (poly A lam k).natDegree = k ∧ (poly A lam k).leadingCoeff =
    Polynomial.C (k.factorial : ℚ)⁻¹ * (1+4*Polynomial.X)^k
  stable_range : ∀ k n, 2*k+1 ≤ n → TC_A1.a n k = stable A lam k n
  polynomial : ∀ k n, 2*k+1 ≤ n → rat (TC_A1.a n k) = (poly A lam k).eval (n : RQ)
  sharp : ∀ k : ℕ, 1 ≤ k → TC_A1.a (2*k) k - stable A lam k (2*k) = 3^(k-1)*u^k
  sharp_one : ∀ k : ℕ, 1 ≤ k →
    (TC_A1.a (2*k) k).eval 1 - (stable A lam k (2*k)).eval 1 = 3^(k-1)

/-- Theorem 1.1. -/
theorem tc_thm_stability : Stability := by
  have h := solution.laws
  have hs (k n : ℕ) (hn : 2*k+1 ≤ n) : TC_A1.a n k = stable A lam k n :=
    (bridge.2 k n).symm.trans (h.stability k n hn)
  have hb (k : ℕ) (hk : 1 ≤ k) :
      TC_A1.a (2*k) k - stable A lam k (2*k) = 3^(k-1)*u^k := by
    rw [← bridge.2]
    exact ((h.boundary tops).2 k hk).2
  refine ⟨⟨h.pole.a0,h.pole.l0⟩,h.evaluation,h.integral,(h.marked units).degree,hs,
    fun k n hn => (congrArg rat (hs k n hn)).trans (h.evaluation k n).symm,hb,?_⟩
  intro k hk
  rw [← Polynomial.eval_sub,hb k hk]
  simp [u]

structure Cumulants : Prop where
  integral : ∀ k : ℕ, 1 ≤ k → rat (cumulant A k) = logCoeff A k ∧
    rat (cumulant lam k) = logCoeff lam k
  linear : ∀ k n : ℕ, 1 ≤ k → 2*k+1 ≤ n →
    cumulant (TC_A1.P n : S) k = cumulant A k + n * cumulant lam k ∧
    logCoeff (TC_A1.P n : S) k = logCoeff A k + n * logCoeff lam k

/-- Corollary 1.2. The rational logarithm is PowerSeries.logOf after base change. -/
theorem tc_cor_cumulants : Cumulants := by
  refine ⟨solution.laws.log_integral, fun k n hk hn => ?_⟩
  rw [← row]
  exact solution.laws.cumulants k n hk hn

def inversionProb (k j n : ℕ) : ℝ :=
  ((TC_A1.a n k).coeff j : ℝ) / realEval 1 (TC_A1.a n k)

theorem inversion_count (n k j : ℕ) : inversionProb k j n =
    ((univ.filter fun x : TC_A1.Orbit n => x.K = k ∧ x.inv = j).card : ℝ) /
      (univ.filter fun x : TC_A1.Orbit n => x.K = k).card := by
  have num : (TC_A1.a n k).coeff j =
      ((univ.filter fun x : TC_A1.Orbit n => x.K = k ∧ x.inv = j).card : ℤ) := by
    rw [TC_A1.a,TC_A1.P,TC_A1.count_coeff,Polynomial.finsetSum_coeff]
    simp only [true_and,← filter_filter,Polynomial.coeff_X_pow]
    rw [card_filter,Nat.cast_sum]
    simp [eq_comm]
  rw [inversionProb,num,Int.cast_natCast,TC_A1.a,TC_A1.P,TC_A1.count_coeff,map_sum]
  simp [show (Polynomial.X : R) = u from rfl]

structure Binomial : Prop where
  orbitLaw : ∀ n k j, inversionProb k j n =
    ((univ.filter fun x : TC_A1.Orbit n => x.K = k ∧ x.inv = j).card : ℝ) /
      (univ.filter fun x : TC_A1.Orbit n => x.K = k).card
  positive : ∀ k, ∀ᶠ n in atTop, 0 < realEval 1 (TC_A1.a n k)
  limit : ∀ k j, Tendsto (inversionProb k j) atTop (𝓝 ((binomialLaw k).coeff j)) ∧
    (fun n => inversionProb k j n - (binomialLaw k).coeff j)
      =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹)
  uniform : ∀ k, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
    |inversionProb k j n - (binomialLaw k).coeff j| ≤ c / n

/-- Corollary 1.3, with the same error constant at every inversion index. -/
theorem tc_cor_binomial : Binomial := by
  have h := solution.laws.marked units
  have he (k j : ℕ) : probability Y k j = inversionProb k j := by
    funext n
    rw [probability, bridge.2]
    rfl
  exact ⟨inversion_count,fun k => by simpa only [bridge.2] using h.positive k,
    fun k j => by simpa only [he] using h.limit k j,
    fun k => by simpa only [he] using h.uniform k⟩

structure Identity : Prop where
  orbitCount : ∀ k n, (TC_A1.a n k).eval 0 =
    ((univ.filter fun x : TC_A1.Orbit n => x.K = k ∧ ∀ i, x.b i = i).card : ℤ)
  polynomial : ∀ k n : ℕ, k+1 ≤ n →
    (poly (specS A) (specS lam) k).eval (n : RQ) =
      Polynomial.C (((TC_A1.a n k).eval 0 : ℤ) : ℚ)
  degree : ∀ k, (poly (specS A) (specS lam) k).natDegree = k ∧
    (poly (specS A) (specS lam) k).leadingCoeff = Polynomial.C (k.factorial : ℚ)⁻¹
  stability : ∀ k n, k+1 ≤ n → (TC_A1.a n k).eval 0 = (stable A lam k n).eval 0
  sharp : ∀ k : ℕ, 1 ≤ k → (TC_A1.a k k).eval 0 - (stable A lam k k).eval 0 = 3^(k-1)
  linear : ∀ k n : ℕ, 1 ≤ k → k+1 ≤ n →
    let y := specS (TC_A1.P n : S)
    cumulant y k = cumulant (specS A) k + n * cumulant (specS lam) k ∧
    logCoeff y k = logCoeff (specS A) k + n * logCoeff (specS lam) k

/-- Theorem 6.1. -/
theorem tc_thm_identity : Identity := by
  have h := solution.laws.identity identityBlocks
  refine ⟨?_,?_,(solution.laws.marked units).degree_at_zero,
    fun k n hn => by rw [← bridge.2]; exact h.stability k n hn,
    fun k hk => by rw [← bridge.2]; exact h.sharp k hk,
    fun k n hk hn => by rw [← row]; exact h.cumulants k n hk hn⟩
  · intro k n
    simp only [TC_A1.a,TC_A1.P,TC_A1.id_count,true_and,TC_A1.Orbit.inv_zero]
  · intro k n hn
    rw [poly_eval solution.laws.pole.specialize.l0,stable_spec,← bridge.2,h.stability k n hn]
    simp [rat,zeroU]

def StrictAt (n k : ℕ) (v : ℝ) : Prop :=
  realEval v (TC_A1.a n (k-1)) * realEval v (TC_A1.a n (k+1)) < realEval v (TC_A1.a n k)^2

private theorem reflect_one (n k : ℕ) (hk : k ≤ n.choose 2) :
    realEval 1 (TC_A1.a n (n.choose 2-k)) = realEval 1 (TC_A1.a n k) := by
  have e (p : R) : realEval 1 p = (p.eval 1 : ℤ) := by
    change p.eval₂ (Int.castRingHom ℝ) 1 = _
    simp
  rw [e,e,TC_A1.color_symmetry n k hk]

/-- Corollary 7.1, at both ends of the unmarked sequence. -/
theorem tc_cor_logconcavity (k : ℕ) (hk : 1 ≤ k) :
    (∀ v : ℝ, 0 ≤ v → ∀ᶠ n in atTop, StrictAt n k v) ∧
    ∀ᶠ n in atTop, StrictAt n (n.choose 2-k) 1 := by
  have low (v : ℝ) (hv : 0 ≤ v) : ∀ᶠ n in atTop, StrictAt n k v := by
    simpa only [StrictAt,bridge.2] using (solution.laws.marked units).strict k hk v hv
  refine ⟨low,?_⟩
  filter_upwards [low 1 zero_le_one,eventually_ge_atTop (k+2)] with n h hn
  have hnk : k+1 ≤ n.choose 2 := by
    have h' := Nat.choose_le_choose 2 hn
    apply le_trans _ h'
    rw [Nat.choose_two_right, show k+2-1 = k+1 by omega]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by nlinarith)
  unfold StrictAt at *
  rw [show n.choose 2-k-1 = n.choose 2-(k+1) by omega,
    show n.choose 2-k+1 = n.choose 2-(k-1) by omega,
    reflect_one _ _ hnk, reflect_one _ _ (by omega), reflect_one _ _ (by omega), mul_comm]
  exact h

namespace Spatial

open TC_A1 (Orbit middle)
open TC_A1.Orbit

/-- The short block, or one of the four choices at the ends of the long block. -/
abbrev Tile := Option (TC_A1.Top.Word 1 1 0)
abbrev Word (k : ℕ) := Fin k → Tile
abbrev Starts (k : ℕ) := Fin k → ℕ
abbrev Board := Σ n, Orbit n

theorem five : Fintype.card Tile = 5 := by
  simp [Tile, TC_A1.Top.Word]

def width : Tile → ℕ
  | none => 2
  | some _ => 3

def block : (t : Tile) → Orbit (width t + 1)
  | none => TC_A1.Identity.build (k := 0) (fun _ => false, fun _ => false)
  | some w => TC_A1.Top.build w le_rfl le_rfl

theorem block_spec (t : Tile) : middle (block t) ∧ (block t).K = 1 := by
  cases t with
  | none => exact (TC_A1.unit_three _).2 rfl
  | some w =>
    exact (TC_A1.unit_four _).2 ⟨w,rfl,fun v h => TC_A1.Top.unique le_rfl le_rfl v h⟩

theorem exhaustive {n : ℕ} (x : Orbit n) (hm : middle x) (hk : x.K = 1) :
    ∃ t, (⟨n,x⟩ : Board) = ⟨width t + 1,block t⟩ := by
  rcases TC_A1.unit_sizes x hm hk with rfl | rfl
  · exact ⟨none,congrArg (Sigma.mk 3) ((TC_A1.unit_three x).1 ⟨hm,hk⟩)⟩
  · obtain ⟨w,rfl,_⟩ := (TC_A1.unit_four x).1 ⟨hm,hk⟩
    exact ⟨some w,rfl⟩

private theorem ends (t : Tile) : (block t).Clean (width t) := by
  simpa using (block_spec t).1.2.1.2

private theorem begins (t : Tile) : (block t).Clean 0 := (block_spec t).1.1.2

private theorem inside (t : Tile) (i : ℕ) (hi : 0 < i) (hj : i < width t) :
    ¬ (block t).Clean i :=
  (block_spec t).1.2.2.2 i (by simpa) hi

variable {n m k : ℕ}

/-- An initial run of d zero steps, followed by the first positive block,
then a suffix sharing its first clean position with the end of the block. -/
def attach (d : ℕ) (t : Tile) (y : Orbit (m+1)) (hy : y.Clean 0) :
    Orbit (d+(width t+m)+1) :=
  glue (std (d+1)) (glue (block t) y (ends t) hy) (std_clean _ _)
    ((clean_left (ends t) hy (Nat.zero_le _)).mpr (begins t))

def placed (d : ℕ) (t : Tile) (y : Orbit (m+1)) (hy : y.Clean 0) : Board :=
  ⟨_,attach d t y hy⟩

private theorem boundary (d : ℕ) (t : Tile) (y : Orbit (m+1)) (hy : y.Clean 0) :
    let x := (placed d t y hy).2
    (∀ i ≤ d, x.Clean i) ∧ x.Clean (d+width t) ∧
      ∀ i, 0 < i → i < width t → ¬ x.Clean (d+i) := by
  change (∀ i ≤ d, (attach d t y hy).Clean i) ∧ _
  dsimp only [placed,attach]
  refine ⟨fun i hi => (clean_left _ _ hi).mpr (std_clean _ _),
    (clean_right _ _ _).mpr ((clean_left _ _ le_rfl).mpr (ends t)),?_⟩
  intro i hi hj hc
  exact inside t i hi hj ((clean_left (ends t) hy hj.le).mp ((clean_right _ _ i).mp hc))

private theorem first_le {d e : ℕ} {t v : Tile} {y : Orbit (m+1)} {z : Orbit (n+1)}
    {hy : y.Clean 0} {hz : z.Clean 0} (h : placed d t y hy = placed e v z hz) :
    d ≤ e := by
  have b := boundary d t y hy
  rw [h] at b
  by_contra! he
  exact (boundary e v z hz).2.2 1 Nat.one_pos (by cases v <;> simp [width]) (b.1 _ he)

private theorem width_le {d : ℕ} {t v : Tile} {y : Orbit (m+1)} {z : Orbit (n+1)}
    {hy : y.Clean 0} {hz : z.Clean 0} (h : placed d t y hy = placed d v z hz) :
    width t ≤ width v := by
  have b := boundary d v z hz
  rw [← h] at b
  by_contra! he
  exact (boundary d t y hy).2.2 _ (by cases v <;> simp [width]) he b.2.1

private theorem cut_inj {d r : ℕ} {l l' : Orbit (d+1)} {y y' : Orbit (r+1)}
    {hl : l.Clean d} {hl' : l'.Clean d} {hy : y.Clean 0} {hy' : y'.Clean 0}
    (h : glue l y hl hy = glue l' y' hl' hy') : l = l' ∧ y = y' := by
  have e : ((⟨l,hl⟩,⟨y,hy⟩) : TC_A1.pieces d r) = (⟨l',hl'⟩,⟨y',hy'⟩) :=
    (TC_A1.gluingEquiv d r).injective (Subtype.ext h)
  exact ⟨congrArg (fun p => p.1.val) e,congrArg (fun p => p.2.val) e⟩

private theorem recover {d e : ℕ} {t v : Tile} {y : Orbit (m+1)} {z : Orbit (n+1)}
    {hy : y.Clean 0} {hz : z.Clean 0} (h : placed d t y hy = placed e v z hz) :
    d = e ∧ t = v ∧ (⟨_,y⟩ : Board) = ⟨_,z⟩ := by
  have hde := le_antisymm (first_le h) (first_le h.symm)
  subst e
  have hw := le_antisymm (width_le h) (width_le h.symm)
  have hs : d+(width t+m)+1 = d+(width v+n)+1 := congrArg Sigma.fst h
  have hmn : m = n := by omega
  subst n
  refine ⟨rfl,?_⟩
  cases t <;> cases v <;> try norm_num [width] at hw
  · have eq := eq_of_heq (Sigma.mk.inj h).2
    have he := cut_inj (cut_inj eq).2
    exact ⟨rfl,congrArg (Sigma.mk _) he.2⟩
  · have eq := eq_of_heq (Sigma.mk.inj h).2
    have he := cut_inj (cut_inj eq).2
    exact ⟨congrArg some (TC_A1.Top.unique le_rfl le_rfl _ he.1),congrArg (Sigma.mk _) he.2⟩

/-- An exact decomposition into zero runs and k unit middle blocks.
Indices in s are zero-based. The first and last boundary pieces are singletons.
The recursive shift counts only new colors, omitting the repeated cut. -/
def Trace : (k : ℕ) → Board → Word k → Starts k → Prop
  | 0, x, _, _ => 0 < x.1 ∧ x.2.K = 0
  | k+1, x, w, s =>
    ∃ (m : ℕ) (y : Orbit (m+1)) (hy : y.Clean 0) (r : Starts k),
      x = placed (s 0) (w 0) y hy ∧ Trace k ⟨_,y⟩ (fun i => w i.succ) r ∧
        ∀ i, s i.succ = s 0 + width (w 0) + r i

theorem unique {x : Board} {w v : Word k} {s r : Starts k}
    (h : Trace k x w s) (g : Trace k x v r) : w = v ∧ s = r := by
  induction k generalizing x with
  | zero => exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | succ k ih =>
    obtain ⟨m,y,hy,p,ey,ty,sy⟩ := h
    obtain ⟨n,z,hz,q,ez,tz,sz⟩ := g
    obtain ⟨hd,ht,he⟩ := recover (ey.symm.trans ez)
    rw [he] at ty
    obtain ⟨hw,hs⟩ := ih ty tz
    constructor
    · funext i
      cases i using Fin.cases with
      | zero => exact ht
      | succ j => exact congrFun hw j
    · funext i
      cases i using Fin.cases with
      | zero => exact hd
      | succ j => rw [sy,sz,hd,ht,hs]


private theorem attach_stats (d : ℕ) (t : Tile) (y : Orbit (m+1)) (hy : y.Clean 0) :
    (attach d t y hy).K = 1 + y.K ∧ (attach d t y hy).Clean 0 := by
  refine ⟨?_,(boundary d t y hy).1 0 (Nat.zero_le _)⟩
  unfold attach
  rw [(glue_stats _ _).1,(glue_stats _ _).1, ((std _).K_zero).2 rfl,
    zero_add, (block_spec t).2]

/-- Enough room for the shared endpoints, also allowing consecutive blocks. -/
structure Fits (n : ℕ) (w : Word k) (s : Starts k) : Prop where
  room : ∀ i, s i + width (w i) < n
  sep : ∀ i j, i < j → s i + width (w i) ≤ s j

theorem realize {w : Word k} {s : Starts k} (hn : 0 < n) (h : Fits n w s) :
    ∃ x : Orbit n, x.K = k ∧ x.Clean 0 ∧ Trace k ⟨n,x⟩ w s := by
  induction k generalizing n with
  | zero =>
    have hz := ((std n).K_zero).2 rfl
    exact ⟨std n,hz,std_clean _ _,hn,hz⟩
  | succ k ih =>
    let d := s 0
    let t := w 0
    let m := n - (d + width t) - 1
    let r : Starts k := fun i => s i.succ - (d + width t)
    have size : n = d+(width t+m)+1 := by
      have : d + width t < n := h.room 0
      unfold m
      omega
    have shift (i : Fin k) : s i.succ = d + width t + r i :=
      (Nat.add_sub_of_le (h.sep 0 _ (Fin.succ_pos i))).symm
    have fit : Fits (m+1) (fun i : Fin k => w i.succ) r := by
      constructor
      · intro i
        have hi := h.room i.succ
        rw [shift] at hi
        omega
      · intro i j hij
        have hi := h.sep _ _ (Fin.succ_lt_succ_iff.mpr hij)
        rw [shift,shift] at hi
        omega
    obtain ⟨y,hk,hy,ty⟩ := ih (Nat.succ_pos m) fit
    suffices ∃ x : Orbit (d+(width t+m)+1), x.K = k+1 ∧ x.Clean 0 ∧
        Trace (k+1) ⟨_,x⟩ w s by
      exact size.symm ▸ this
    obtain ⟨he,hc⟩ := attach_stats d t y hy
    exact ⟨attach d t y hy,by omega,hc,m,y,hy,r,rfl,ty,shift⟩

abbrev Energy (n k : ℕ) := {x : Orbit n // x.K = k}

def good (x : Energy n k) := ∃ w s, Trace k ⟨n,x.val⟩ w s

def mesh (n k : ℕ) := n - 3*k
abbrev Grid (n k : ℕ) := Fin k → Fin (mesh n k)

def starts (z : Grid n k) : Starts k :=
  fun i => (z (Tuple.sort z i)).val + 3*i.val

theorem grid_fits (w : Word k) (z : Grid n k) : Fits n w (starts z) := by
  have hw (i) : width (w i) ≤ 3 := by cases w i <;> simp [width]
  constructor
  · intro i
    have ht := (z (Tuple.sort z i)).isLt
    have hu : mesh n k = n - 3*k := rfl
    have := hw i
    unfold starts
    omega
  · intro i j hij
    have hm : (z (Tuple.sort z i)).val ≤ (z (Tuple.sort z j)).val :=
      (Tuple.monotone_sort z) hij.le
    have := hw i
    unfold starts
    omega

abbrev Sample (n k : ℕ) := Word k × Grid n k
abbrev Labelled (n k : ℕ) := Energy n k × Equiv.Perm (Fin k)

def draw (hn : 0 < n) (p : Sample n k) : Labelled n k :=
  let h := realize hn (grid_fits p.1 p.2)
  (⟨h.choose,h.choose_spec.1⟩,Tuple.sort p.2)

theorem draw_trace (hn : 0 < n) (p : Sample n k) :
    Trace k ⟨n,(draw hn p).1.val⟩ p.1 (starts p.2) :=
  (realize hn (grid_fits p.1 p.2)).choose_spec.2.2

theorem draw_injective (hn : 0 < n) : Function.Injective (draw (k := k) hn) := by
  intro p q eq
  have ht := draw_trace hn p
  rw [eq] at ht
  obtain ⟨hw,hs⟩ := unique ht (draw_trace hn q)
  have hp : Tuple.sort p.2 = Tuple.sort q.2 := congrArg Prod.snd eq
  refine Prod.ext hw ?_
  funext j
  obtain ⟨i,rfl⟩ := (Tuple.sort q.2).surjective j
  have h := congrFun hs i
  simp only [starts,hp,add_left_inj] at h
  exact Fin.ext h

theorem count_energy (n k : ℕ) :
    realEval 1 (TC_A1.a n k) = (Fintype.card (Energy n k) : ℝ) := by
  rw [TC_A1.a, TC_A1.P, TC_A1.count_coeff, map_sum]
  simp [Energy,Fintype.card_subtype,show (Polynomial.X : R) = u from rfl]

private theorem card_word (k : ℕ) : Fintype.card (Word k) = 5^k := by
  simp [Word]

private theorem card_grid (n k : ℕ) : Fintype.card (Grid n k) = mesh n k ^ k := by
  simp [Grid]

private theorem card_sample (n k : ℕ) : Fintype.card (Sample n k) = 5^k * mesh n k ^ k := by
  unfold Sample
  rw [Fintype.card_prod,card_word,card_grid]

private theorem card_label (n k : ℕ) :
    Fintype.card (Labelled n k) = k.factorial * Fintype.card (Energy n k) := by
  unfold Labelled
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,mul_comm]

/-- The missing mass after labeling the orbits by an independent permutation. -/
def missing (k n : ℕ) : ℝ :=
  1 - (Fintype.card (Sample n k) : ℝ) / Fintype.card (Labelled n k)

def mean (f : Energy n k → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card (Energy n k)

private theorem compare (hn : 0 < n) (hp : 0 < (Fintype.card (Energy n k) : ℝ))
    (f : Energy n k → ℝ) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |mean f - (∑ p : Sample n k, f (draw hn p).1) / Fintype.card (Labelled n k)| ≤
      C * missing k n := by
  let g : Labelled n k → ℝ := fun q => f q.1
  let L : ℝ := Fintype.card (Labelled n k)
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have hL : 0 < L := by unfold L; rw [card_label,Nat.cast_mul]; positivity
  have avg : mean f = (∑ q, g q) / L := by
    unfold mean L
    rw [card_label,Nat.cast_mul,Fintype.sum_prod_type]
    simp only [g,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    field_simp
  let I := univ.image (draw (k := k) hn)
  have eq : (∑ q ∈ I, g q) = ∑ p : Sample n k, f (draw hn p).1 :=
    sum_image (draw_injective hn).injOn
  rw [avg,← eq,← sub_div,← sum_sdiff_eq_sub (subset_univ I),abs_div,abs_of_pos hL]
  apply (div_le_iff₀ hL).2
  calc
    _ ≤ ∑ q ∈ univ \ I, |g q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ univ \ I, C := sum_le_sum (fun q _ => hb q.1)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ I),Nat.cast_sub
        (card_le_card (subset_univ I)),card_univ]
      have hi : I.card = Fintype.card (Sample n k) := by
        unfold I
        rw [card_image_of_injective _ (draw_injective hn),card_univ]
      rw [hi]
      change (L - _) * C = C * (1 - _ / L) * L
      field_simp

private theorem positive (k : ℕ) :
    ∀ᶠ n in atTop, 0 < (Fintype.card (Energy n k) : ℝ) := by
  simpa only [count_energy] using tc_cor_binomial.positive k

private theorem normalized_count (k n : ℕ) :
    (Fintype.card (Labelled n k) : ℝ) / (n : ℝ)^k =
      normValue Y k (realEval 1).toAddMonoidHom n := by
  rw [card_label,Nat.cast_mul,normValue,bridge.2,← count_energy]
  rfl

/-- Divide the two counts by n^k. The deficit is controlled by the lower
coefficients of the stable polynomial and the loss of 3k grid cells. -/
theorem missing_rate (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop, missing k n ≤ c / n := by
  let L := (realEval 1).toAddMonoidHom
  let D := normValue Y k L
  let g := lower (scaled A lam k) k L
  let Q := (5 : ℝ)^k
  have hQ : 0 < Q := by unfold Q; positivity
  have h5 : L ((1+4*u)^k) = Q := by
    change realEval 1 _ = (5:ℝ)^k
    norm_num [map_ofNat]
  have ht : Tendsto D atTop (𝓝 Q) := by
    rw [← h5]
    exact solution.laws.pole.normalized_limit bridge.1 units k L
  let b := |g 0| + 1
  have hb : g 0 < b := lt_of_le_of_lt (le_abs_self _) (lt_add_one _)
  let c := b + Q * k * (3*k : ℝ)
  have hc : 0 ≤ c := by unfold c b; positivity
  refine ⟨c / (Q/2),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (3*k),ht.eventually (lt_mem_nhds (half_lt_self hQ)),
    (lower_tendsto (scaled A lam k) k L).eventually (gt_mem_nhds hb)] with n hn hd hg
  change Q/2 < D n at hd
  change g (n : ℝ)⁻¹ < b at hg
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD : 0 < D n := lt_trans (by positivity) hd
  have hn' : 3*(k : ℝ) ≤ n := by exact_mod_cast hn.le
  have ds : D n = Q + (n : ℝ)⁻¹ * g (n : ℝ)⁻¹ :=
    (solution.laws.pole.normalized bridge.1 units k L n (by omega)).trans (by rw [h5])
  let S₀ := (Fintype.card (Sample n k) : ℝ) / (n : ℝ)^k
  have hs : S₀ = Q * (1 + -(3*(k : ℝ)/n))^k := by
    unfold S₀ Q
    rw [card_sample,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mesh,Nat.cast_sub hn.le]
    push_cast
    rw [mul_div_assoc,← div_pow,sub_div,div_self hp.ne',sub_eq_add_neg]
  have err : D n - S₀ ≤ c / n := by
    have ha : -2 ≤ -(3*(k : ℝ)/n) := by
      have := (div_le_one hp).2 hn'
      linarith
    have hpow := mul_le_mul_of_nonneg_left (one_add_mul_le_pow ha k) hQ.le
    have hlow := mul_le_mul_of_nonneg_left hg.le (inv_nonneg.mpr hp.le)
    rw [ds,hs]
    unfold c
    simp only [div_eq_mul_inv] at *
    linarith
  have hm : missing k n = (D n - S₀) / D n := by
    rw [sub_div,div_self hD.ne']
    change _ = 1 - S₀ / normValue Y k L n
    unfold S₀ L
    rw [← normalized_count,div_div_div_cancel_right₀ (by positivity)]
    rfl
  rw [hm,div_right_comm c]
  exact (div_le_div_of_nonneg_right err hD.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hd.le)

def exception (k n : ℕ) : ℝ :=
  ((univ.filter fun x : Energy n k => ¬good x).card : ℝ) / Fintype.card (Energy n k)

theorem exceptional_rate (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop, exception k n ≤ c / n := by
  obtain ⟨c,hc,he⟩ := missing_rate k
  refine ⟨c,hc,?_⟩
  filter_upwards [he,positive k,eventually_gt_atTop 0] with n h hp hn
  let f : Energy n k → ℝ := fun x => if ¬good x then 1 else 0
  have hm : mean f = exception k n := by
    simp [mean,exception,card_filter,f]
  have hz (p : Sample n k) : f (draw hn p).1 = 0 :=
    ite_eq_right (not_not.mpr ⟨_,_,draw_trace hn p⟩)
  have e := compare hn hp f (C := 1) (by intro x; unfold f; split <;> simp)
  simp only [hm,hz,sum_const_zero,zero_div,sub_zero,one_mul] at e
  exact (le_abs_self _).trans (e.trans h)

open MeasureTheory

abbrev Points (k : ℕ) := Fin k → ℝ

/-- Paper positions are one-based. -/
def scaledStarts (n : ℕ) (s : Starts k) : Points k := fun i => ((s i : ℝ) + 1) / n

def ordered (x : Points k) : Points k := x ∘ Tuple.sort x

def cube (k : ℕ) : Set (Points k) := Set.univ.pi fun _ => Set.Ico (0:ℝ) 1

/-- Product Lebesgue probability on the unit cube, tested after sorting. -/
def orderMean (f : Points k → ℝ) : ℝ := ∫ x in cube k, f (ordered x)

private theorem cube_meas (k : ℕ) : MeasurableSet (cube k) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico

theorem cube_volume (k : ℕ) : volume (cube k) = 1 := by
  rw [cube,Real.volume_pi_Ico]
  simp

private def cell (z : Grid n k) : Set (Points k) :=
  Set.univ.pi fun i => Set.Ico ((z i).val / (mesh n k : ℝ))
    (((z i).val + 1 : ℝ) / mesh n k)

private theorem cell_meas (z : Grid n k) : MeasurableSet (cell z) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico

private theorem cell_vol (z : Grid n k) :
    volume (cell z) = ENNReal.ofReal ((mesh n k : ℝ)⁻¹) ^ k := by
  rw [cell,Real.volume_pi_Ico]
  have h (i : Fin k) : ((z i).val + 1 : ℝ) / mesh n k - (z i).val / (mesh n k : ℝ) =
      (mesh n k : ℝ)⁻¹ := by ring
  simp only [h,prod_const,card_univ,Fintype.card_fin]

private theorem in_cube {z : Grid n k} {x : Points k} (hx : x ∈ cell z) : x ∈ cube k := by
  intro i hi
  have hl : ((z i).val + 1 : ℝ) ≤ mesh n k := by exact_mod_cast (z i).isLt
  have hm : 0 < (mesh n k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (z i).val]
  exact ⟨le_trans (by positivity) (hx i hi).1,lt_of_lt_of_le (hx i hi).2 ((div_le_one hm).2 hl)⟩

private theorem in_cell {x : Points k} (hx : x ∈ cube k)
    (hm : 0 < mesh n k) (z : Grid n k) :
    x ∈ cell z ↔ ∀ i, (z i).val = ⌊x i * mesh n k⌋₊ := by
  have hp : 0 < (mesh n k : ℝ) := by positivity
  have hn (i) : 0 ≤ x i * (mesh n k : ℝ) :=
    mul_nonneg (hx i (Set.mem_univ _)).1 hp.le
  constructor
  · intro h i
    obtain ⟨ha,hb⟩ := h i (Set.mem_univ _)
    exact ((Nat.floor_eq_iff (hn i)).2 ⟨(div_le_iff₀ hp).1 ha,(lt_div_iff₀ hp).1 hb⟩).symm
  · intro h i _
    simp only [Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp,h]
    exact ⟨Nat.floor_le (hn i),Nat.lt_floor_add_one _⟩

private def stepFun (f : Points k → ℝ) (n : ℕ) (x : Points k) : ℝ :=
  ∑ z : Grid n k, (cell z).indicator (fun _ => f (scaledStarts n (starts z))) x

private theorem step_out (f : Points k → ℝ) (n : ℕ) {x : Points k} (hx : x ∉ cube k) :
    stepFun f n x = 0 :=
  sum_eq_zero fun _ _ => Set.indicator_of_notMem (fun h => hx (in_cube h)) _

private theorem step_in (f : Points k → ℝ) {x : Points k} (hx : x ∈ cube k)
    (hm : 0 < mesh n k) :
    stepFun f n x = f (fun i => ((⌊ordered x i * mesh n k⌋₊ : ℝ) + 3*i.val + 1) / n) := by
  have hp : 0 < (mesh n k : ℝ) := by positivity
  let z : Grid n k := fun i => ⟨⌊x i * mesh n k⌋₊,by
    obtain ⟨ha,hb⟩ := hx i (Set.mem_univ _)
    exact (Nat.floor_lt (mul_nonneg ha hp.le)).2 (mul_lt_of_lt_one_left hp hb)⟩
  have hs : z ∘ Tuple.sort z = z ∘ Tuple.sort x := by
    apply Tuple.unique_monotone (Tuple.monotone_sort z)
    intro i j hij
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right ((Tuple.monotone_sort x) hij) hp.le)
  unfold stepFun
  rw [sum_eq_single_of_mem z (mem_univ _),Set.indicator_of_mem ((in_cell hx hm z).2 (fun _ => rfl))]
  · congr 1
    funext i
    simp only [scaledStarts,starts,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [show z (Tuple.sort z i) = z (Tuple.sort x i) from congrFun hs i]
    rfl
  · intro y _ hy
    apply Set.indicator_of_notMem
    intro h
    exact hy (funext fun i => Fin.ext ((in_cell hx hm y).1 h i))

private theorem integrate_cell (f : Points k → ℝ) (z : Grid n k) :
    Integrable ((cell z).indicator (fun _ => f (scaledStarts n (starts z)))) volume :=
  (integrable_indicator_iff (cell_meas z)).2
    (integrableOn_const (by rw [cell_vol]; finiteness))

private theorem step_integral (f : Points k → ℝ) (n : ℕ) :
    (∫ x, stepFun f n x) =
      (∑ z : Grid n k, f (scaledStarts n (starts z))) / (mesh n k : ℝ)^k := by
  unfold stepFun
  rw [integral_finsetSum _ (fun z _ => integrate_cell f z),sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [integral_indicator (cell_meas z),setIntegral_const,measureReal_def,cell_vol,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,inv_pow,
    div_eq_mul_inv,mul_comm]

private theorem mesh_pos (k : ℕ) : ∀ᶠ n in atTop, 0 < mesh n k := by
  filter_upwards [eventually_gt_atTop (3*k)] with n hn
  exact Nat.sub_pos_of_lt hn

private theorem floor_limit (x a : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    Tendsto (fun n : ℕ => ((⌊x * mesh n k⌋₊ : ℝ) + a) / n) atTop (𝓝 x) := by
  have lim (b : ℝ) : Tendsto (fun n : ℕ => x + b/n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_const_nhds (x := b)).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (a-x*(3*k)-1)) (lim (a-x*(3*k))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (3*k)] with n hn
    have h : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have he : (mesh n k : ℝ) = n - 3*(k:ℝ) := by
      rw [mesh,Nat.cast_sub hn.le]; push_cast; rfl
    have hl := Nat.lt_floor_add_one (x * (mesh n k : ℝ))
    rw [he] at hl ⊢
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (3*k)] with n hn
    have h : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have he : (mesh n k : ℝ) = n - 3*(k:ℝ) := by
      rw [mesh,Nat.cast_sub hn.le]; push_cast; rfl
    have hl := Nat.floor_le (show 0 ≤ x * (mesh n k : ℝ) by positivity)
    rw [he] at hl ⊢
    field_simp
    linarith

/-- The grid average tends to the order-statistic integral. Its cells have equal
volume. Sorting commutes with taking floors, including on tied coordinates. -/
theorem grid_limit (f : Points k → ℝ) (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ => (∑ z : Grid n k, f (scaledStarts n (starts z))) /
      (mesh n k : ℝ)^k) atTop (𝓝 (orderMean f)) := by
  simp_rw [← step_integral]
  unfold orderMean
  rw [← integral_indicator (cube_meas k)]
  apply tendsto_integral_filter_of_dominated_convergence ((cube k).indicator (fun _ => C))
  · exact Eventually.of_forall fun n =>
      (integrable_finsetSum _ fun z _ => integrate_cell (n := n) f z).aestronglyMeasurable
  · filter_upwards [mesh_pos k] with n hn
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ cube k
    · rw [Set.indicator_of_mem hx,Real.norm_eq_abs,step_in f hx hn]
      exact hb _
    · rw [Set.indicator_of_notMem hx,step_out f n hx,norm_zero]
  · exact (integrable_indicator_iff (cube_meas k)).2
      (integrableOn_const (by rw [cube_volume]; simp))
  · apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ cube k
    · rw [Set.indicator_of_mem hx]
      have ht : Tendsto (fun n : ℕ => fun i : Fin k =>
          ((⌊ordered x i * mesh n k⌋₊ : ℝ) + 3*i.val + 1) / n) atTop (𝓝 (ordered x)) := by
        apply tendsto_pi_nhds.2
        intro i
        simp only [add_assoc]
        exact floor_limit _ _ (hx (Tuple.sort x i) (Set.mem_univ _)).1 k
      apply (hf.continuousAt.tendsto.comp ht).congr'
      filter_upwards [mesh_pos k] with n hn
      exact (step_in f hx hn).symm
    · simp only [Set.indicator_of_notMem hx,step_out f _ hx]
      exact tendsto_const_nhds

/-- A bounded test on positions with a prescribed word, zero on all other
orbits. Uniqueness ensures the choice of a decomposition is immaterial. -/
def observe (w : Word k) (f : Points k → ℝ) (x : Energy n k) : ℝ :=
  if h : ∃ s, Trace k ⟨n,x.val⟩ w s then f (scaledStarts n h.choose) else 0

def jointMean (w : Word k) (f : Points k → ℝ) (n : ℕ) : ℝ :=
  mean (n := n) (observe w f)

theorem observe_trace {x : Energy n k} {v : Word k} {s : Starts k}
    (h : Trace k ⟨n,x.val⟩ v s) (w : Word k) (f : Points k → ℝ) :
    observe w f x = if v = w then f (scaledStarts n s) else 0 := by
  unfold observe
  split_ifs with he hw hw
  · rw [(unique he.choose_spec h).2]
  · exact (hw (unique h he.choose_spec).1).elim
  · subst v
    exact (he ⟨_,h⟩).elim
  · rfl

private theorem sum_draw (hn : 0 < n) (w : Word k) (f : Points k → ℝ) :
    (∑ p : Sample n k, observe w f (draw hn p).1) =
      ∑ z : Grid n k, f (scaledStarts n (starts z)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [fun v z => observe_trace (draw_trace hn (v,z)) w f]
  simp [sum_ite_irrel]

private theorem missing_limit (k : ℕ) : Tendsto (missing k) atTop (𝓝 0) := by
  obtain ⟨c,_,hc⟩ := missing_rate k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop) ?_ hc
  filter_upwards [positive k,eventually_gt_atTop 0] with n hp hn
  simpa [mean] using compare hn hp (fun _ => 0) (C := 1) (by simp)

private theorem grid_weight (k : ℕ) : Tendsto
    (fun n : ℕ => (mesh n k : ℝ)^k / Fintype.card (Labelled n k)) atTop (𝓝 (1 / (5:ℝ)^k)) := by
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub (missing_limit k)).div_const (5^k : ℝ)
  rw [sub_zero] at ht
  apply ht.congr
  intro n
  dsimp only [missing]
  rw [sub_sub_cancel,card_sample,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_right_comm,mul_div_cancel_left₀ _ (by positivity)]

/-- Factorization on every word and every bounded continuous test is joint
weak convergence with a discrete first factor. -/
theorem joint_limit (w : Word k) (f : Points k → ℝ) (hf : Continuous f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (jointMean w f) atTop (𝓝 (orderMean f / 5^k)) := by
  let approx := fun n : ℕ =>
    (∑ z : Grid n k, f (scaledStarts n (starts z))) / Fintype.card (Labelled n k)
  have ht : Tendsto approx atTop (𝓝 (orderMean f / 5^k)) := by
    have e := (grid_limit f hf hb).mul (grid_weight k)
    rw [← mul_div_assoc,mul_one] at e
    apply e.congr'
    filter_upwards [mesh_pos k] with n hn
    unfold approx
    rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have herr : Tendsto (fun n => jointMean w f n - approx n) atTop (𝓝 0) := by
    have he := (missing_limit k).const_mul C
    rw [mul_zero] at he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using he.neg) he
    all_goals
      filter_upwards [positive k,eventually_gt_atTop 0] with n hp hn
      have h := compare hn hp (observe w f) (C := C) (by
        intro x
        unfold observe
        split
        · exact hb _
        · simpa using hC)
      rw [sum_draw] at h
      first | exact (abs_le.mp h).1 | exact (abs_le.mp h).2
  simpa using herr.add ht

theorem word_limit (w : Word k) :
    Tendsto (jointMean w (fun _ => 1)) atTop (𝓝 (1 / (5:ℝ)^k)) := by
  have e : orderMean (k := k) (fun _ => 1) = 1 := by
    rw [orderMean,setIntegral_const,measureReal_def,cube_volume]
    simp
  simpa only [e] using joint_limit w (fun _ => 1) continuous_const (C := 1) (by simp)

/-- The starts are genuine shared clean indices. Between the endpoints of
each prescribed block every position is dirty, and all other positions reset. -/
theorem cuts {x : Board} {w : Word k} {s : Starts k} (h : Trace k x w s) (j : ℕ) :
    x.2.Clean j ↔ ∀ i, j ≤ s i ∨ s i + width (w i) ≤ j := by
  induction k generalizing x j with
  | zero =>
    have he := x.2.K_zero.mp h.2
    rw [he]
    exact iff_of_true (std_clean _ _) (fun i => Fin.elim0 i)
  | succ k ih =>
    obtain ⟨m,y,hy,r,rfl,ht,hs⟩ := h
    have hb := boundary (s 0) (w 0) y hy
    by_cases hj : j ≤ s 0
    · refine iff_of_true (hb.1 _ hj) (fun i => Or.inl ?_)
      cases i using Fin.cases with
      | zero => exact hj
      | succ i => rw [hs]; omega
    by_cases hj' : j < s 0 + width (w 0)
    · refine iff_of_false ?_ (fun g => by have := g 0; omega)
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : s 0 ≤ j)
      rw [ha]
      exact hb.2.2 _ (by omega) (by omega)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : s 0 + width (w 0) ≤ j)
    dsimp only [placed,attach]
    rw [Nat.add_assoc (s 0) (width (w 0)) a,clean_right,clean_right]
    change (⟨m+1,y⟩ : Board).2.Clean a ↔ _
    rw [ih ht]
    constructor
    · intro g i
      cases i using Fin.cases with
      | zero => omega
      | succ i => rw [hs]; have := g i; omega
    · intro g i
      have := g i.succ
      rw [hs] at this
      omega

theorem ordered_starts {x : Board} {w : Word k} {s : Starts k} (h : Trace k x w s) :
    Fits x.1 w s ∧ StrictMono s := by
  suffices Fits x.1 w s by
    refine ⟨this,fun i j hij => ?_⟩
    have ht : 0 < width (w i) := by cases w i <;> simp [width]
    exact lt_of_lt_of_le (by omega) (this.sep i j hij)
  induction k generalizing x with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨m,y,hy,r,rfl,ht,hs⟩ := h
    have p : Fits (m+1) (fun i : Fin k => w i.succ) r := ih ht
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => change _ < s 0+(width (w 0)+m)+1; omega
      | succ i =>
        change _ < s 0+(width (w 0)+m)+1
        rw [hs]
        have := p.room i
        omega
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        rw [hs]
        cases i using Fin.cases with
        | zero => omega
        | succ i =>
          rw [hs]
          have := p.sep i j (Fin.succ_lt_succ_iff.mp hij)
          omega

/-- The marginal on good orbits, using the same full energy-k denominator. -/
theorem positions_limit (f : Points k → ℝ) (hf : Continuous f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∑ w : Word k, jointMean w f n) atTop (𝓝 (orderMean f)) := by
  have ht := tendsto_finsetSum (univ : Finset (Word k)) (fun w _ => joint_limit w f hf hb)
  rw [sum_const,card_univ,card_word,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity)] at ht
  exact ht

/-- Even after conditioning on the whole ordered word, the limit is unchanged. -/
theorem conditional_limit (w : Word k) (f : Points k → ℝ) (hf : Continuous f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => jointMean w f n / jointMean w (fun _ => 1) n)
      atTop (𝓝 (orderMean f)) := by
  have ht := (joint_limit w f hf hb).div (word_limit w) (by positivity)
  rw [div_div_div_cancel_right₀ (by positivity),div_one] at ht
  exact ht

/-- Joint weak convergence is expressed on each atom of the finite word
space. The k coordinates in the cube integral have the product uniform law. -/
structure SpatialLaw : Prop where
  alphabet : Fintype.card Tile = 5
  classify : ∀ {n} (x : Orbit n), middle x → x.K = 1 →
    ∃ t, (⟨n,x⟩ : Board) = ⟨width t + 1,block t⟩
  unambiguous : ∀ {k x} {w v : Word k} {s r : Starts k},
    Trace k x w s → Trace k x v r → w = v ∧ s = r
  positions : ∀ {k x} {w : Word k} {s : Starts k}, Trace k x w s → Fits x.1 w s ∧ StrictMono s
  resets : ∀ {k x} {w : Word k} {s : Starts k}, Trace k x w s →
    ∀ j, x.2.Clean j ↔ ∀ i, j ≤ s i ∨ s i + width (w i) ≤ j
  rare : ∀ k, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop, exception k n ≤ c / n
  types : ∀ {k} (w : Word k), Tendsto (jointMean w (fun _ => 1)) atTop (𝓝 (1 / (5:ℝ)^k))
  startsLaw : ∀ {k} (f : Points k → ℝ), Continuous f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
    Tendsto (fun n => ∑ w : Word k, jointMean w f n) atTop (𝓝 (orderMean f))
  joint : ∀ {k} (w : Word k) (f : Points k → ℝ), Continuous f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
    Tendsto (jointMean w f) atTop (𝓝 (orderMean f / 5^k))
  conditional : ∀ {k} (w : Word k) (f : Points k → ℝ), Continuous f → ∀ {C : ℝ}, (∀ x, |f x| ≤ C) →
    Tendsto (fun n => jointMean w f n / jointMean w (fun _ => 1) n) atTop (𝓝 (orderMean f))

end Spatial

/-- Proposition 6.2. -/
theorem tc_prop_spatial : Spatial.SpatialLaw where
  alphabet := Spatial.five
  classify := Spatial.exhaustive
  unambiguous := Spatial.unique
  positions := Spatial.ordered_starts
  resets := Spatial.cuts
  rare := Spatial.exceptional_rate
  types := Spatial.word_limit
  startsLaw := Spatial.positions_limit
  joint := Spatial.joint_limit
  conditional := Spatial.conditional_limit

/-- Both audited results, their common inputs and the six paper statements. -/
structure Main : Prop where
  combinatorics : TC_A1.Core
  renewal : Renewal 2 N U V W
  unitBlocks : UnitBlocks U V W
  topBlocks : TopBlocks N U V W
  identityInput : IdentityBlocks (specT N) (specT U) (specT V) (specT W)
  formalLaws : Laws N U V W solution.r lam A solution.E solution.H solution.B
  coefficients : ∀ k n, a Y k n = TC_A1.a n k
  polynomials : ∀ n, PowerSeries.coeff n Y = (TC_A1.P n : S)
  stability : Stability
  cumulants : Cumulants
  binomial : Binomial
  identity : Identity
  spatial : Spatial.SpatialLaw
  logconcavity : ∀ k : ℕ, 1 ≤ k →
    (∀ v : ℝ, 0 ≤ v → ∀ᶠ n in atTop, StrictAt n k v) ∧
    ∀ᶠ n in atTop, StrictAt n (n.choose 2-k) 1

theorem tc_main : Main :=
  ⟨TC_A1.tc_a1_main,bridge.1,units,tops,identityBlocks,solution.laws,bridge.2,row,
    tc_thm_stability,tc_cor_cumulants,tc_cor_binomial,tc_thm_identity,tc_prop_spatial,
    tc_cor_logconcavity⟩

end Proofs.TriangleCoefficientStability.TC_ASM
