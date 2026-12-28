import Mathlib

/-!
# Colored interlacing triangles, shared cuts and extremal blocks

Positions and colors are numbered from zero. We extend a finite array by the
standard rows beyond its end. In particular equality of arrays is ordinary
function equality and a cut needs no dependent casts.
-/

noncomputable section
namespace Proofs.TriangleCoefficientStability.TC_A1

open Finset
open scoped Classical

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

structure Orbit (n : ℕ) where
  b : ℕ → ℕ
  A : ℕ → Finset ℕ
  inj : Function.Injective b
  tail : ∀ i, n ≤ i → b i = i
  size : ∀ i, (A i).card = i+1
  mem : ∀ i, b i ∈ A i
  step : ∀ i, (A i).erase (b i) ⊆ A (i+1)
  bound : ∀ i, i < n → A i ⊆ range n
  rest : ∀ i, n ≤ i → A i = range (i+1)

variable {n : ℕ}

namespace Orbit

@[ext] theorem ext {x y : Orbit n} (hb : ∀ i, x.b i = y.b i)
    (ha : ∀ i, x.A i = y.A i) : x = y := by
  cases x; cases y; congr <;> exact funext (by assumption)

def std (n : ℕ) : Orbit n where
  b := id
  A i := range (i+1)
  inj := Function.injective_id
  tail _ _ := rfl
  size _ := card_range _
  mem _ := by simp
  step i := (erase_subset ..).trans (range_mono (by omega))
  bound i hi := range_mono hi
  rest _ _ := rfl

variable (x : Orbit n)

theorem lt {i : ℕ} (hi : i < n) : x.b i < n :=
  mem_range.mp (x.bound i hi (x.mem i))

def perm : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨x.b i, x.lt i.isLt⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => Fin.ext (x.inj (congrArg Fin.val h)))

def active (i : Fin n) : Finset (Fin n) := univ.filter fun a => a.val ∈ x.A i

instance : Finite (Orbit n) := by
  apply Finite.of_injective (fun y : Orbit n => (y.perm, y.active))
  intro y z h
  have hb := congrArg Prod.fst h
  have ha := congrArg Prod.snd h
  apply ext
  · intro i
    by_cases hi : i < n
    · exact congrArg Fin.val (DFunLike.congr_fun (show y.perm = z.perm from hb) ⟨i,hi⟩)
    · rw [y.tail i (by omega), z.tail i (by omega)]
  · intro i
    by_cases hi : i < n
    · ext a
      by_cases hu : a < n
      · have e := congrFun (show y.active = z.active from ha) ⟨i,hi⟩
        simpa [active] using (show (⟨a,hu⟩ : Fin n) ∈ y.active ⟨i,hi⟩ ↔ _ from
          Finset.ext_iff.mp e ⟨a,hu⟩)
      · exact iff_of_false (fun h => hu (mem_range.mp (y.bound i hi h)))
          (fun h => hu (mem_range.mp (z.bound i hi h)))
    · rw [y.rest _ (by omega), z.rest _ (by omega)]

instance : Fintype (Orbit n) := Fintype.ofFinite _

def e (i : ℕ) := ((x.A i).filter fun a => x.b i < a).card
def K := ∑ i ∈ range n, x.e i
def invAt (i : ℕ) := ((range i).filter fun j => x.b i < x.b j).card
def inv := ∑ i ∈ range n, x.invAt i
def D := ∑ i ∈ range n, (i - x.b i)
def Closed (i : ℕ) := ∀ j ≤ i, x.b j ≤ i
def Clean (i : ℕ) := x.Closed i ∧ x.b i = i ∧ x.A i = range (i+1)
def bad := ((range n).filter fun i => ¬ x.Clean i).card
def gaps := ((range n).filter fun i => ¬ x.Closed i).card
def pair (i : ℕ) := x.A (i+1) \ (x.A i).erase (x.b i)

theorem first : x.A 0 = {x.b 0} := by
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (x.mem 0)) (by simp [x.size])

theorem last (hn : 0 < n) : x.A (n-1) = range n :=
  eq_of_subset_of_card_le (x.bound _ (by omega)) (by rw [card_range, x.size]; omega)

theorem transition (i : ℕ) :
    x.A (i+1) = (x.A i).erase (x.b i) ∪ x.pair i ∧
    (x.pair i).card = 2 ∧ Disjoint (x.pair i) ((x.A i).erase (x.b i)) := by
  refine ⟨(union_sdiff_of_subset (x.step i)).symm, ?_, sdiff_disjoint⟩
  rw [pair, card_sdiff_of_subset (x.step i), card_erase_of_mem (x.mem i), x.size, x.size]
  omega

theorem prefix_image {i : ℕ} (h : x.Closed i) :
    (range (i+1)).image x.b = range (i+1) := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.lt_succ_of_le (h j (Nat.le_of_lt_succ (mem_range.mp hj))))
  · rw [card_image_of_injective _ x.inj]

theorem right {i j : ℕ} (h : x.Closed i) (hj : i < j) : i < x.b j := by
  by_contra! he
  have hm : x.b j ∈ range (i+1) := mem_range.mpr (by omega)
  rw [← x.prefix_image h] at hm
  obtain ⟨a,ha,eq⟩ := mem_image.mp hm
  have := x.inj eq
  have := mem_range.mp ha
  omega

theorem image_all : (range n).image x.b = range n := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (x.lt (mem_range.mp hj))
  · rw [card_image_of_injective _ x.inj]

theorem lower (i : ℕ) : i ≤ x.b i + x.e i := by
  have h : x.A i ⊆ range (x.b i + 1) ∪ ((x.A i).filter fun a => x.b i < a) := by
    intro a ha
    simp only [mem_union, mem_range, mem_filter, ha, true_and]
    omega
  have hc := (card_le_card h).trans (card_union_le ..)
  rw [x.size, card_range] at hc
  unfold e
  omega

theorem e_zero (i : ℕ) : x.e i = 0 ↔ ∀ a ∈ x.A i, a ≤ x.b i := by
  simp [e, filter_eq_empty_iff]

theorem clean_iff (i : ℕ) : x.Clean i ↔ x.e i = 0 ∧ x.Closed i := by
  constructor
  · rintro ⟨h,hb,ha⟩
    exact ⟨(x.e_zero i).mpr (by simp [hb,ha,Nat.lt_succ_iff]),h⟩
  · rintro ⟨he,h⟩
    have hb := h i le_rfl
    have := x.lower i
    refine ⟨h,by omega,eq_of_subset_of_card_le ?_ (by rw [card_range,x.size])⟩
    intro a ha
    have := (x.e_zero i).mp he a ha
    exact mem_range.mpr (by omega)


theorem crossing {i : ℕ} (hi : i < n) (h : ¬x.Closed i) :
    ∃ j < n, i < j ∧ x.b j ≤ i := by
  by_contra! hf
  have hs : range (i+1) ⊆ (range (i+1)).image x.b := by
    intro a ha
    have ha' := mem_range.mp ha
    have hm : a ∈ range n := mem_range.mpr (by omega)
    rw [← x.image_all] at hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j,mem_range.mpr (by
      have := hf j (mem_range.mp hj)
      omega), rfl⟩
  have he := eq_of_subset_of_card_le hs (by rw [card_image_of_injective _ x.inj])
  apply h
  intro j hj
  have hm : x.b j ∈ range (i+1) := he.symm ▸
    (mem_image_of_mem x.b (mem_range.mpr (show j < i+1 by omega)))
  exact Nat.le_of_lt_succ (mem_range.mp hm)

theorem gaps_le : x.gaps ≤ x.D := by
  have hs : (range n).filter (fun i => ¬x.Closed i) ⊆
      (range n).biUnion (fun j => Ico (x.b j) j) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    obtain ⟨j,hj,hij,hb⟩ := x.crossing (mem_range.mp hi) h
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_Ico.mpr ⟨hb,hij⟩⟩
  exact (card_le_card hs).trans (by simpa [D] using
    (card_biUnion_le (s := range n) (t := fun j => Ico (x.b j) j)))

theorem D_le : x.D ≤ x.K :=
  sum_le_sum fun i _ => by have := x.lower i; omega

private theorem local_bound (i : ℕ) :
    (if ¬x.Clean i then 1 else 0 : ℕ) ≤ x.e i + (if ¬x.Closed i then 1 else 0) := by
  by_cases hc : x.Closed i <;> by_cases he : x.e i = 0 <;>
    simp [x.clean_iff,hc,he]
  omega

theorem bad_le_add : x.bad ≤ x.K + x.gaps := by
  rw [bad, gaps, card_filter, card_filter, K, ← sum_add_distrib]
  exact sum_le_sum fun i _ => x.local_bound i

theorem defect_bound : x.D ≤ x.K ∧ x.gaps ≤ x.D ∧ x.bad ≤ 2*x.K :=
  ⟨x.D_le,x.gaps_le,by have := x.D_le; have := x.gaps_le; have := x.bad_le_add; omega⟩

theorem std_clean (m i : ℕ) : (std m).Clean i := ⟨fun _ h => h,rfl,rfl⟩

theorem K_zero : x.K = 0 ↔ x = std n := by
  constructor
  · intro h
    have hb : x.bad = 0 := by have := x.defect_bound; omega
    have hc : ∀ i, x.Clean i := by
      intro i
      by_cases hi : i < n
      · by_contra he
        have : 0 < x.bad := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, he⟩⟩
        omega
      · refine ⟨?_, x.tail i (by omega), x.rest i (by omega)⟩
        intro j hj
        by_cases h' : j < n
        · have := x.lt h'; omega
        · rw [x.tail j (by omega)]; omega
    exact ext (fun i => (hc i).2.1) (fun i => (hc i).2.2)
  · rintro rfl
    exact sum_eq_zero fun i _ => ((std n).clean_iff i).mp (std_clean n i) |>.1

/-- Saturation forces every descent to be a one-step return to a closed prefix. -/
theorem tight (h : x.bad = 2*x.K) {i : ℕ} (hi : i < n) :
    i - x.b i = x.e i ∧ x.e i ≤ 1 ∧ (x.e i ≠ 0 → x.Closed i) := by
  have hd := x.D_le
  have hg := x.gaps_le
  have ha := x.bad_le_add
  have hD : x.D = x.K := by omega
  have hB : x.bad = x.K + x.gaps := by omega
  rw [bad, gaps, card_filter, card_filter, K, ← sum_add_distrib] at hB
  have h1 := (sum_eq_sum_iff_of_le (fun j _ => x.local_bound j)).mp hB i (mem_range.mpr hi)
  have h2 := (sum_eq_sum_iff_of_le (s := range n) (f := fun j => j-x.b j) (g := x.e)
    (fun j _ => by have := x.lower j; omega)).mp hD i (mem_range.mpr hi)
  refine ⟨h2, ?_, ?_⟩
  · split_ifs at h1 <;> omega
  · intro he; by_contra hc; simp [hc] at h1; split at h1 <;> omega

theorem swap (h : x.bad = 2*x.K) {i : ℕ} (hi : i < n) (hc : ¬x.Closed i) :
    i+1 < n ∧ x.b i = i+1 ∧ x.b (i+1) = i ∧ x.e i = 0 ∧ x.e (i+1) = 1 ∧
    x.Closed (i+1) ∧ (∀ j < i, x.b j < i) := by
  obtain ⟨j,hj,hij,hb⟩ := x.crossing hi hc
  obtain ⟨hd,hle,hcl⟩ := x.tight h hj
  have he := mt (x.tight h hi).2.2 hc
  have h0 : x.e i = 0 := by omega
  have hj' : j = i+1 := by omega
  subst j
  have hh := hcl (by omega)
  have prev : ∀ j < i, x.b j < i := by
    intro t ht
    have hp : x.Closed (i-1) := by
      by_contra hn
      obtain ⟨a,ha,ha',ha''⟩ := x.crossing (by omega) hn
      have := x.tight h ha
      have : a = i := by omega
      subst a; omega
    have := hp t (by omega); omega
  have hbi := hh i (by omega)
  have : i < x.b i := by
    by_contra! ht
    apply hc
    intro t ht'
    rcases lt_or_eq_of_le ht' with h'|rfl
    · exact (prev t h').le
    · exact ht
  exact ⟨hj,by omega,by omega,h0,by omega,hh,prev⟩

theorem equality (h : x.bad = 2*x.K) {i : ℕ} (hi : i < n) :
    x.Clean i ∨ (¬x.Closed i ∧ i+1 < n ∧ x.b i = i+1 ∧ x.b (i+1) = i ∧
      x.e i = 0 ∧ x.e (i+1) = 1) ∨
      (0 < i ∧ ¬x.Closed (i-1) ∧ x.b (i-1) = i ∧ x.b i = i-1 ∧
        x.e (i-1) = 0 ∧ x.e i = 1) := by
  by_cases hc : x.Closed i
  · by_cases he : x.e i = 0
    · exact .inl ((x.clean_iff i).mpr ⟨he,hc⟩)
    have := x.tight h hi
    have hp : ¬x.Closed (i-1) := fun hp => by
      have := x.right hp (show i-1 < i by omega); omega
    have hs := x.swap h (by omega) hp
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hs
    exact .inr (.inr ⟨by omega,hp,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1⟩)
  · obtain ⟨h1,h2,h3,h4,h5,_⟩ := x.swap h hi hc
    exact .inr (.inl ⟨hc,h1,h2,h3,h4,h5⟩)

theorem inv_zero : x.inv = 0 ↔ ∀ i, x.b i = i := by
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < n
      · have hle : i ≤ x.b i := by
          by_contra! h'
          have := x.inj (ih (x.b i) h'); omega
        have hm : i ∈ range n := mem_range.mpr hi
        rw [← x.image_all] at hm
        obtain ⟨j,hj,hji⟩ := mem_image.mp hm
        have hj' := mem_range.mp hj
        rcases lt_trichotomy j i with lt|rfl|gt
        · have := ih j lt; omega
        · exact hji
        · have h0 := (sum_eq_zero_iff_of_nonneg (s := range n) (f := x.invAt)
            (fun _ _ => Nat.zero_le _)).mp h j hj
          by_contra he
          have : 0 < x.invAt j :=
            card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr gt,by omega⟩⟩
          omega
      · exact x.tail _ (by omega)
  · intro h
    apply sum_eq_zero
    intro i _
    simp [invAt,h,filter_eq_empty_iff]
    omega

theorem std_inv (m : ℕ) : (std m).inv = 0 := ((std m).inv_zero).mpr fun _ => rfl


/-- Build an orbit from the finite array, checking only the in-range constraints. -/
def pack (m : ℕ) (s : ℕ → ℕ) (f : ℕ → Finset ℕ)
    (hin : ∀ i < m, ∀ j < m, s i = s j → i = j)
    (hsize : ∀ i < m, (f i).card = i+1)
    (hmem : ∀ i < m, s i ∈ f i)
    (hstep : ∀ i, i+1 < m → (f i).erase (s i) ⊆ f (i+1))
    (hb : ∀ i < m, f i ⊆ range m) : Orbit m where
  b i := if i < m then s i else i
  A i := if i < m then f i else range (i+1)
  inj := by
    intro i j e
    dsimp only at e
    split_ifs at e with hi hj hj
    · exact hin _ hi _ hj e
    · have := mem_range.mp (hb i hi (hmem i hi)); omega
    · have := mem_range.mp (hb j hj (hmem j hj)); omega
    · exact e
  tail i hi := ite_eq_right (by omega)
  size i := by split <;> simp_all only [card_range]
  mem i := by split <;> simp_all only [mem_range, Nat.lt_succ_self]
  step i := by
    by_cases hi : i+1 < m
    · simp only [ite_eq_left hi, ite_eq_left (show i < m by omega)]
      exact hstep i hi
    rw [ite_eq_right hi]
    apply (erase_subset ..).trans
    split
    · exact (hb i (by omega)).trans (range_mono (by omega))
    · exact range_mono (by omega)
  bound i hi := by rw [ite_eq_left hi]; exact hb i hi
  rest i hi := ite_eq_right (by omega)

theorem keep {a i j : ℕ} (ha : a ∈ x.A i) (hij : i ≤ j)
    (hne : ∀ t, i ≤ t → t < j → a ≠ x.b t) : a ∈ x.A j := by
  induction j, hij using Nat.le_induction with
  | base => exact ha
  | succ j h ih =>
    exact x.step j (mem_erase.mpr ⟨hne j h (by omega),ih fun t ht h' => hne t ht (by omega)⟩)

theorem before {d i : ℕ} (hc : x.Clean d) (hi : i ≤ d) : x.A i ⊆ range (d+1) := by
  intro a ha
  by_contra hn
  have := x.keep ha hi fun t _ ht e => hn (mem_range.mpr (by
    have := hc.1 t ht.le; omega))
  rw [hc.2.2] at this
  contradiction

theorem after {d : ℕ} (hc : x.Clean d) (j : ℕ) : range d ⊆ x.A (d+j) := by
  intro a ha
  have h := mem_range.mp ha
  apply x.keep (i := d) (by rw [hc.2.2]; exact mem_range.mpr (by omega)) (by omega)
  intro t ht _ he
  rcases eq_or_lt_of_le ht with rfl|lt
  · have := hc.2.1; omega
  · have := x.right hc.1 lt; omega

def up (d : ℕ) (s : Finset ℕ) := range d ∪ s.image (d+·)
def down (d : ℕ) (s : Finset ℕ) := ((s \ range d).image (· - d))

@[simp] theorem mem_up {a d : ℕ} {s : Finset ℕ} :
    a ∈ up d s ↔ a < d ∨ (d ≤ a ∧ a-d ∈ s) := by
  simp only [up, mem_union, mem_range, mem_image]
  constructor
  · rintro (h|⟨i,hi,rfl⟩)
    · exact .inl h
    · exact .inr ⟨by omega,by simpa⟩
  · rintro (h|⟨h,hi⟩)
    · exact .inl h
    · exact .inr ⟨_,hi,by omega⟩

@[simp] theorem mem_down {a d : ℕ} {s : Finset ℕ} :
    a ∈ down d s ↔ d+a ∈ s := by
  simp only [down, mem_image, mem_sdiff, mem_range]
  constructor
  · rintro ⟨i,⟨hi,h⟩,eq⟩
    rwa [show d+a=i by omega]
  · intro h; exact ⟨_,⟨h,by omega⟩,by omega⟩

theorem up_card (d : ℕ) (s : Finset ℕ) : (up d s).card = d+s.card := by
  rw [up,card_union_of_disjoint,card_range,card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)]
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  have := mem_range.mp ha; omega

@[simp] theorem up_down {d : ℕ} {s : Finset ℕ} (h : range d ⊆ s) :
    up d (down d s) = s := by
  ext a
  simp only [mem_up,mem_down]
  by_cases e : a < d
  · simp [e,h (mem_range.mpr e)]
  · rw [Nat.add_sub_of_le (by omega : d ≤ a)]; simp [e,show d ≤ a by omega]

@[simp] theorem down_up (d : ℕ) (s : Finset ℕ) : down d (up d s) = s := by
  ext; simp

@[simp] theorem up_range (d i : ℕ) : up d (range i) = range (d+i) := by
  ext; simp; omega

variable {d m : ℕ}

def left (hc : x.Clean d) : Orbit (d+1) :=
  pack _ x.b x.A (fun _ _ _ _ h => x.inj h) (fun i _ => x.size i)
    (fun i _ => x.mem i) (fun i _ => x.step i) (fun i hi => x.before hc (by omega))

theorem ge_cut (hc : x.Clean d) (j : ℕ) : d ≤ x.b (d+j) := by
  cases j with
  | zero => simp [hc.2.1]
  | succ j => exact (x.right hc.1 (by omega)).le

def rightPart (hc : x.Clean d) (hn : n = d+m+1) : Orbit (m+1) :=
  pack _ (fun j => x.b (d+j)-d) (fun j => down d (x.A (d+j)))
    (by
      intro i _ j _ e
      have := x.ge_cut hc i
      have := x.ge_cut hc j
      have := x.inj (show x.b (d+i) = x.b (d+j) by omega); omega)
    (by
      intro i _
      have h := up_card d (down d (x.A (d+i)))
      rw [up_down (x.after hc i),x.size] at h
      omega)
    (by
      intro i _
      rw [mem_down,Nat.add_sub_of_le (x.ge_cut hc i)]
      exact x.mem _)
    (by
      intro i _ a ha
      simp only [mem_erase,mem_down] at ha
      rw [mem_down,← Nat.add_assoc]
      exact x.step _ (mem_erase.mpr ⟨by omega,ha.2⟩))
    (by
      intro i hi a ha
      have := mem_range.mp (x.bound (d+i) (by omega) (mem_down.mp ha))
      exact mem_range.mpr (by omega))

variable (l : Orbit (d+1)) (r : Orbit (m+1))

def glue (hl : l.Clean d) (hr : r.Clean 0) : Orbit (d+m+1) where
  b i := if i < d then l.b i else d + r.b (i-d)
  A i := if i < d then l.A i else up d (r.A (i-d))
  inj := by
    have lb : ∀ i < d, l.b i < d := fun i hi => by
      have := hl.1 i hi.le
      have : l.b i ≠ l.b d := l.inj.ne hi.ne
      have := hl.2.1; omega
    intro i j he
    dsimp only at he
    split_ifs at he with hi hj hj
    · exact l.inj he
    · have := lb _ hi; omega
    · have := lb _ hj; omega
    · have := r.inj (Nat.add_left_cancel he); omega
  tail i hi := by rw [ite_eq_right (by omega),r.tail _ (by omega)]; omega
  size i := by
    split
    · exact l.size _
    · rw [up_card,r.size]; omega
  mem i := by
    split
    · exact l.mem _
    · simp [r.mem]
  step i := by
    intro a ha
    simp only [mem_erase] at ha
    by_cases hi : i < d
    · simp only [ite_eq_left hi] at ha
      have hh := l.step i (mem_erase.mpr ha)
      split
      · exact hh
      · have hd : i+1 = d := by omega
        rw [hd,hl.2.2] at hh
        rw [hd,Nat.sub_self,hr.2.2,up_range]; exact hh
    · simp only [ite_eq_right hi,mem_up] at ha
      simp only [ite_eq_right (show ¬ i+1 < d by omega),mem_up]
      rcases ha.2 with h|⟨h,he⟩
      · exact .inl h
      · rw [show i+1-d = i-d+1 by omega]
        exact .inr ⟨h,r.step _ (mem_erase.mpr ⟨by omega,he⟩)⟩
  bound i hi := by
    split
    · exact (l.bound _ (by omega)).trans (range_mono (by omega))
    · intro a ha
      rw [mem_range]
      rcases mem_up.mp ha with h|⟨h,hh⟩
      · omega
      · have := mem_range.mp (r.bound _ (by omega) hh); omega
  rest i hi := by
    rw [ite_eq_right (by omega),r.rest _ (by omega),up_range]
    congr 1; omega

variable {l r} (hl : l.Clean d) (hr : r.Clean 0)
include hl hr

theorem glue_left {i : ℕ} (hi : i ≤ d) :
    (glue l r hl hr).b i = l.b i ∧ (glue l r hl hr).A i = l.A i := by
  rcases lt_or_eq_of_le hi with h|rfl
  · simp [glue,h]
  · simp only [glue,lt_self_iff_false,ite_false,Nat.sub_self,hr.2.1,hr.2.2,hl.2.1,hl.2.2,up_range,Nat.add_zero,and_self]

theorem glue_right (i : ℕ) :
    (glue l r hl hr).b (d+i) = d + r.b i ∧
    (glue l r hl hr).A (d+i) = up d (r.A i) := by simp [glue]

theorem clean_left {i : ℕ} (hi : i ≤ d) :
    (glue l r hl hr).Clean i ↔ l.Clean i := by
  rw [Clean,Clean,(glue_left hl hr hi).1,(glue_left hl hr hi).2]
  have he : (glue l r hl hr).Closed i ↔ l.Closed i := by
    unfold Closed
    exact forall_congr' fun j => forall_congr' fun hj => by rw [(glue_left hl hr (hj.trans hi)).1]
  rw [he]

theorem clean_right (i : ℕ) :
    (glue l r hl hr).Clean (d+i) ↔ r.Clean i := by
  have he : (glue l r hl hr).Closed (d+i) ↔ r.Closed i := by
    constructor
    · intro h j hj
      have := h (d+j) (by omega)
      rw [(glue_right hl hr j).1] at this; omega
    · intro h j hj
      by_cases hd : j < d
      · rw [(glue_left hl hr hd.le).1]; have := hl.1 _ hd.le; omega
      · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ j)
        rw [(glue_right hl hr a).1]; have := h a (by omega); omega
  rw [Clean,Clean,he,(glue_right hl hr i).1,(glue_right hl hr i).2,
    Nat.add_right_inj,Nat.add_assoc,← up_range]
  have hi : Function.Injective (up d) := Function.LeftInverse.injective (g := down d) (down_up d)
  rw [hi.eq_iff]


theorem glue_stats :
    (glue l r hl hr).K = l.K + r.K ∧ (glue l r hl hr).inv = l.inv + r.inv := by
  have add : ∀ f g h : ℕ → ℕ, (∀ i < d, f i = g i) →
      (∀ j, f (d+j) = h j) → g d = 0 →
      ∑ i ∈ range (d+m+1), f i = ∑ i ∈ range (d+1), g i + ∑ j ∈ range (m+1), h j := by
    intro f g h hf hh hz
    rw [Nat.add_assoc,sum_range_add,sum_range_succ g,hz,add_zero]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => hf _ (mem_range.mp hi))
      (sum_congr rfl fun j _ => hh j)
  constructor
  · unfold K
    refine add _ _ _ ?_ ?_ (((l.clean_iff d).mp hl).1)
    · intro i hi; rw [e,e,(glue_left hl hr hi.le).1,(glue_left hl hr hi.le).2]
    · intro j
      rw [e,e,(glue_right hl hr j).1,(glue_right hl hr j).2]
      have h : {a ∈ up d (r.A j) | d+r.b j < a} =
          ({a ∈ r.A j | r.b j < a}).image (d+·) := by
        ext a
        simp only [mem_filter,mem_up,mem_image]
        constructor
        · rintro ⟨hh,ha⟩
          exact ⟨a-d,⟨hh.resolve_left (by omega) |>.2,by omega⟩,by omega⟩
        · rintro ⟨i,⟨hi,he⟩,rfl⟩; simp [hi,he]
      rw [h,card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)]
  · unfold inv
    apply add
    · intro i hi
      unfold invAt
      apply congrArg Finset.card
      exact filter_congr fun j hj => by
        rw [(glue_left hl hr hi.le).1,(glue_left hl hr ((mem_range.mp hj).trans hi).le).1]
    · intro j
      unfold invAt
      have h : {i ∈ range (d+j) | (glue l r hl hr).b (d+j) < (glue l r hl hr).b i} =
          ({i ∈ range j | r.b j < r.b i}).image (d+·) := by
        ext i
        simp only [mem_filter,mem_range,mem_image,(glue_right hl hr j).1]
        by_cases hi : i < d
        · rw [(glue_left hl hr hi.le).1]
          have := hl.1 _ hi.le
          constructor
          · intro h; omega
          · rintro ⟨a,_,h⟩; omega
        · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ i)
          simp [(glue_right hl hr a).1]
      rw [h,card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)]
    · simp only [invAt,hl.2.1,card_eq_zero,filter_eq_empty_iff,mem_range,not_lt]
      exact fun _ h => hl.1 _ h.le

omit hl hr

theorem left_clean (hc : x.Clean d) : (x.left hc).Clean d := by
  refine ⟨fun j hj => ?_,by simp [left,pack,hc.2.1],by simp [left,pack,hc.2.2]⟩
  simpa [left,pack,hj] using hc.1 j hj

theorem right_clean (hc : x.Clean d) (hn : n = d+m+1) : (x.rightPart hc hn).Clean 0 := by
  have h : (x.rightPart hc hn).b 0 = 0 := by simp [rightPart,pack,hc.2.1]
  refine ⟨fun j hj => by rw [show j = 0 by omega,h],h,?_⟩
  rw [first,h]; simp

theorem glue_surj (y : Orbit (d+m+1)) (hc : y.Clean d) :
    ∃ (a : Orbit (d+1)) (b : Orbit (m+1)) (ha : a.Clean d) (hb : b.Clean 0),
      glue a b ha hb = y := by
  refine ⟨_,_,y.left_clean hc,y.right_clean hc (m := m) rfl,?_⟩
  apply ext
  · intro i
    by_cases hi : i < d
    · simp [glue,hi,left,pack,hi.le]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ i)
      rw [(glue_right ..).1]
      by_cases hj : j < m+1
      · simp [rightPart,pack,Nat.le_of_lt_succ hj,Nat.add_sub_of_le (y.ge_cut hc j)]
      · rw [tail _ j (by omega),y.tail _ (by omega)]
  · intro i
    by_cases hi : i < d
    · simp [glue,hi,left,pack,hi.le]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ i)
      rw [(glue_right ..).2]
      by_cases hj : j < m+1
      · simp [rightPart,pack,Nat.le_of_lt_succ hj,up_down (y.after hc j)]
      · rw [rest _ j (by omega),y.rest _ (by omega),up_range,Nat.add_assoc]

theorem glue_inj {a c : Orbit (d+1)} {b f : Orbit (m+1)}
    {ha : a.Clean d} {hb : b.Clean 0} {hc : c.Clean d} {hf : f.Clean 0}
    (h : glue a b ha hb = glue c f hc hf) : a = c ∧ b = f := by
  constructor
  · apply ext <;> intro i <;> by_cases hi : i ≤ d
    · rw [← (glue_left ha hb hi).1,h,(glue_left hc hf hi).1]
    · rw [a.tail i (by omega),c.tail i (by omega)]
    · rw [← (glue_left ha hb hi).2,h,(glue_left hc hf hi).2]
    · rw [a.rest i (by omega),c.rest i (by omega)]
  · apply ext <;> intro i
    · apply Nat.add_left_cancel (n := d)
      rw [← (glue_right ha hb i).1,h,(glue_right hc hf i).1]
    · have hi : Function.Injective (up d) := Function.LeftInverse.injective (g := down d) (down_up d)
      apply hi
      rw [← (glue_right ha hb i).2,h,(glue_right hc hf i).2]


end Orbit

open Orbit
abbrev R := Polynomial ℤ
abbrev Q := Polynomial R
abbrev Series := PowerSeries Q

def weight (x : Orbit n) : Q := Polynomial.monomial x.K (Polynomial.X ^ x.inv)

theorem weight_glue {d m : ℕ} {l : Orbit (d+1)} {r : Orbit (m+1)}
    (hl : l.Clean d) (hr : r.Clean 0) :
    weight (glue l r hl hr) = weight l * weight r := by
  rw [weight,weight,weight,(glue_stats hl hr).1,(glue_stats hl hr).2,pow_add,
    Polynomial.monomial_mul_monomial]

def count (p : Orbit n → Prop) : Q := ∑ x ∈ univ.filter p, weight x

def P (n : ℕ) : Q := count (n := n) fun _ => True
def a (n k : ℕ) : R := (P n).coeff k

theorem count_coeff (p : Orbit n → Prop) (k : ℕ) :
    (count p).coeff k = ∑ x ∈ univ.filter (fun x => p x ∧ x.K = k), (Polynomial.X : R)^x.inv := by
  rw [count,Polynomial.finsetSum_coeff,← filter_filter]
  simp [weight,Polynomial.coeff_monomial,sum_filter]

theorem count_zero (p : Orbit n → Prop) :
    (count p).coeff 0 = if p (std n) then 1 else 0 := by
  rw [count_coeff]
  rw [sum_filter,sum_eq_single (std n)]
  · simp [std_inv,K_zero]
  · intro y _ he; simp [K_zero,he]
  · simp [K_zero,std_inv]

theorem P_constant (n : ℕ) : (P n).coeff 0 = 1 := by simp [P,count_zero]

def noneClean (x : Orbit n) := ∀ i < n, ¬ x.Clean i
def starts (x : Orbit n) := 0 < n ∧ x.Clean 0
def ends (x : Orbit n) := 0 < n ∧ x.Clean (n-1)
def initial (x : Orbit n) := ends x ∧ ∀ i < n-1, ¬ x.Clean i
def terminal (x : Orbit n) := starts x ∧ ∀ i < n, 0 < i → ¬ x.Clean i
def middle (x : Orbit n) :=
  starts x ∧ ends x ∧ 1 < n ∧ ∀ i < n-1, 0 < i → ¬ x.Clean i

def F : Series := PowerSeries.mk P
def N : Series := PowerSeries.mk fun n => count (n := n) noneClean
def U : Series := PowerSeries.mk fun n => count (n := n) initial
def V : Series := PowerSeries.mk fun n => count (n := n+1) terminal
def W : Series := PowerSeries.mk fun n => count (n := n+1) middle
def T : Series := PowerSeries.mk fun n => count (n := n+1) starts

def slice (s : Series) (k n : ℕ) : R := (PowerSeries.coeff n s).coeff k


/-- In the second recurrence the first bottom is already shared. -/
private def takeFrom (shared : Bool) (x : Orbit n) := if shared then starts x else True
private def eligible (shared : Bool) (i : ℕ) := shared = false ∨ 0 < i
private def cutAt (shared : Bool) (i : ℕ) (x : Orbit n) :=
  takeFrom shared x ∧ eligible shared i ∧ x.Clean i ∧
    ∀ j < i, eligible shared j → ¬ x.Clean j
private def noCut (shared : Bool) (x : Orbit n) :=
  takeFrom shared x ∧ ∀ i < n, eligible shared i → ¬ x.Clean i

private theorem partitionCuts (s : Bool) (n : ℕ) :
    count (n := n) (takeFrom s) = count (n := n) (noCut s) +
      ∑ i ∈ range n, count (n := n) (cutAt s i) := by
  simp only [count,sum_filter]
  rw [sum_comm,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : takeFrom s x
  · rw [ite_eq_left h]
    by_cases he : ∃ i, i < n ∧ eligible s i ∧ x.Clean i
    · let i := Nat.find he
      obtain ⟨hi,hel,hc⟩ := Nat.find_spec he
      have hn : ¬noCut s x := fun ht => ht.2 _ hi hel hc
      have hf : cutAt s i x :=
        ⟨h,hel,hc,fun j hj hj' hj'' => Nat.find_min he hj ⟨by omega,hj',hj''⟩⟩
      rw [ite_eq_right hn,zero_add,sum_eq_single_of_mem i (mem_range.mpr hi),
        ite_eq_left hf]
      intro j _ hji
      apply ite_eq_right
      intro hj
      rcases lt_or_gt_of_ne hji with lt|gt
      · exact hf.2.2.2 j lt hj.2.1 hj.2.2.1
      · exact hj.2.2.2 i gt hel hc
    · have hn : noCut s x := ⟨h,fun i hi he' hc => he ⟨i,hi,he',hc⟩⟩
      have hz : ∀ i ∈ range n, ¬cutAt s i x :=
        fun i hi hh => hn.2 i (mem_range.mp hi) hh.2.1 hh.2.2.1
      rw [ite_eq_left hn,sum_eq_zero (fun i hi => ite_eq_right (hz i hi)),add_zero]
  · simp [noCut,cutAt,h]


private theorem cutCount (s : Bool) (d m : ℕ) :
    count (n := d+m+1) (cutAt s d) =
      count (n := d+1) (cutAt s d) * count (n := m+1) starts := by
  have iffL : ∀ {l : Orbit (d+1)} {r : Orbit (m+1)}
      (hl : l.Clean d) (hr : r.Clean 0), cutAt s d (glue l r hl hr) ↔ cutAt s d l := by
    intro l r hl hr
    have ht : takeFrom s (glue l r hl hr) ↔ takeFrom s l := by
      cases s <;> simp [takeFrom,starts,clean_left hl hr (Nat.zero_le _)]
    unfold cutAt
    rw [ht,clean_left hl hr le_rfl]
    have he : ∀ j < d, (glue l r hl hr).Clean j ↔ l.Clean j :=
      fun _ hj => clean_left hl hr hj.le
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => forall_congr' fun hj => by rw [he j hj]
  symm
  unfold count
  rw [sum_mul_sum]
  rw [← sum_product _ _ (fun p => weight p.1 * weight p.2)]
  refine sum_bij (fun p hp => glue p.1 p.2 (mem_filter.mp (mem_product.mp hp).1).2.2.2.1
    (mem_filter.mp (mem_product.mp hp).2).2.2) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,(iffL _ _).mpr (mem_filter.mp (mem_product.mp hp).1).2⟩
  · intro p _ q _ he
    exact Prod.ext (glue_inj he).1 (glue_inj he).2
  · intro y hy
    have h := (mem_filter.mp hy).2
    obtain ⟨l,r,hl,hr,rfl⟩ := glue_surj y h.2.2.1
    exact ⟨(l,r),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(iffL hl hr).mp h⟩,
      mem_filter.mpr ⟨mem_univ _,by exact ⟨by omega,hr⟩⟩⟩,rfl⟩
  · intro p hp; exact (weight_glue _ _).symm

private theorem factorCut (s : Bool) (n d : ℕ) (hd : d ≤ n) :
    count (n := n+1) (cutAt s d) =
      count (n := d+1) (cutAt s d) * count (n := n-d+1) starts := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_sub_cancel_left,cutCount]

private theorem conv (f g : Series) (n : ℕ) :
    PowerSeries.coeff n (f*g) =
      ∑ i ∈ range (n+1), PowerSeries.coeff i f * PowerSeries.coeff (n-i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g) n

theorem first_cut : F = N + U*T := by
  apply PowerSeries.ext
  intro n
  rw [map_add,conv]
  simp only [F,N,U,T,PowerSeries.coeff_mk]
  cases n with
  | zero => simp [P,count,sum_filter,noneClean,initial,ends]
  | succ n =>
    have hp := partitionCuts false (n+1)
    have hn : @noCut (n+1) false = noneClean := by
      funext x; simp [noCut,takeFrom,eligible,noneClean]
    rw [hn] at hp
    change count (n := n+1) (takeFrom false) = _
    refine hp.trans ?_
    rw [sum_range_succ' (fun i => count (n := i) initial * count (n := n+1-i+1) starts),
      show count (n := 0) initial = 0 by simp [count,sum_filter,initial,ends],zero_mul,add_zero]
    congr 1
    apply sum_congr rfl
    intro d hd
    rw [factorCut false n d (Nat.le_of_lt_succ (mem_range.mp hd))]
    have hu : @cutAt (d+1) false d = initial := by
      funext x; simp [cutAt,takeFrom,eligible,initial,ends]
    rw [hu,Nat.add_sub_add_right]

theorem next_cut : T = V + W*T := by
  apply PowerSeries.ext
  intro n
  rw [map_add,conv]
  simp only [T,V,W,PowerSeries.coeff_mk]
  have hp := partitionCuts true (n+1)
  change count (n := n+1) (takeFrom true) = _
  refine hp.trans ?_
  have hv : @noCut (n+1) true = terminal := by
    funext x; simp [noCut,takeFrom,eligible,terminal]
  rw [hv]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [factorCut true n d (Nat.le_of_lt_succ (mem_range.mp hd))]
  have hw : @cutAt (d+1) true d = middle := by
    funext x
    simp [cutAt,takeFrom,eligible,middle,ends,and_assoc,and_left_comm,and_comm]
  rw [hw]

theorem W_no_constant : PowerSeries.constantCoeff W = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,W,PowerSeries.coeff_mk]
  simp [count,sum_filter,middle]

theorem renewal : IsUnit (1-W) ∧ (F-N)*(1-W) = U*V := by
  constructor
  · rw [PowerSeries.isUnit_iff_constantCoeff,map_sub,map_one,W_no_constant,sub_zero]
    exact isUnit_one
  · have hv : V = T - W*T := by linear_combination - next_cut
    rw [first_cut,hv]; ring


theorem zero_terms (n : ℕ) :
    slice N 0 n = (if n = 0 then 1 else 0) ∧ slice U 0 n = (if n = 1 then 1 else 0) ∧
    slice V 0 n = (if n = 0 then 1 else 0) ∧ slice W 0 n = (if n = 1 then 1 else 0) := by
  simp only [slice,N,U,V,W,PowerSeries.coeff_mk,count_zero,noneClean,initial,terminal,
    middle,starts,ends,std_clean]
  have h : ∀ j : ℕ, (∀ i < j, 0 < i → ¬ True) ↔ j ≤ 1 := by
    intro j; constructor
    · intro hh; by_contra! he; exact hh 1 he (by decide) trivial
    · intro hj i hi hp; omega
  have g : ∀ j : ℕ, (∀ i < j, ¬ True) ↔ j = 0 := by
    intro j; constructor
    · intro hh; by_contra he; exact hh 0 (by omega) trivial
    · intro hj i hi; omega
  simp only [h,g,and_true,true_and]
  refine ⟨?_,?_,?_⟩ <;> split_ifs <;> first | rfl | omega

theorem bad_interval (x : Orbit n) {a b : ℕ} (hb : b ≤ n)
    (h : ∀ i < n, ¬x.Clean i ↔ a ≤ i ∧ i < b) : x.bad = b-a := by
  have he : (range n).filter (fun i => ¬x.Clean i) = Ico a b := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    by_cases hi : i < n
    · simp [hi,h i hi]
    · omega
  rw [Orbit.bad,he,Nat.card_Ico]

theorem badN {x : Orbit n} (h : noneClean x) : x.bad = n := by
  simpa using bad_interval x (a := 0) le_rfl (fun i hi => by simp [hi,h i hi])

theorem badU {x : Orbit n} (h : initial x) : x.bad = n-1 := by
  apply bad_interval x (a := 0) (b := n-1) (by omega) _ |>.trans (Nat.sub_zero _)
  intro i hi
  by_cases h' : i < n-1
  · simp [h',h.2 _ h']
  · rw [show i = n-1 by omega]; simp [h.1.2]

theorem badV {x : Orbit (n+1)} (h : terminal x) : x.bad = n := by
  simpa using bad_interval x (a := 1) (b := n+1) le_rfl (fun i hi => by
    by_cases h' : 0 < i
    · simp [h.2 _ hi h',hi,show 1 ≤ i by omega]
    · rw [show i = 0 by omega]; simp [h.1.2])

theorem badW {x : Orbit (n+1)} (h : middle x) : x.bad = n-1 := by
  apply bad_interval x (a := 1) (b := n) (by omega)
  have hl := h.2.1.2
  rw [Nat.add_sub_cancel] at hl
  intro i hi
  by_cases h' : 0 < i
  · by_cases he : i < n
    · simp [h.2.2.2 _ (by omega) h',he,show 1 ≤ i by omega]
    · rw [show i = n by omega]; simp [hl]
  · rw [show i = 0 by omega]; simp [h.1.2]

theorem count_vanish {p : Orbit n → Prop} {k : ℕ} (h : ∀ x, p x → x.K = k → False) :
    (count p).coeff k = 0 := by
  rw [count_coeff]
  apply sum_eq_zero
  intro x hx
  exact (h x (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2).elim

/-- Coefficientwise degree bounds in the length variable. -/
theorem degrees (k n : ℕ) :
    (2*k < n → slice N k n = 0 ∧ slice V k n = 0) ∧
    (2*k+1 < n → slice U k n = 0 ∧ slice W k n = 0) := by
  simp only [slice,N,U,V,W,PowerSeries.coeff_mk]
  constructor <;> intro h <;> constructor <;> apply count_vanish <;> intro x hx he <;>
    have := x.defect_bound
  · have := badN hx; omega
  · have := badV hx; omega
  · have := badU hx; omega
  · have := badW hx; omega

def idSlice (s : Series) (k n : ℕ) : ℤ := Polynomial.eval 0 (slice s k n)

theorem id_count (p : Orbit n → Prop) (k : ℕ) :
    Polynomial.eval 0 ((count p).coeff k) =
      ((univ.filter fun x => (p x ∧ x.K = k) ∧ x.inv = 0).card : ℤ) := by
  rw [count_coeff,Polynomial.eval_finsetSum,card_filter,Nat.cast_sum,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : x.inv = 0
  · simp [h]
  · simp [h,zero_pow h]

theorem id_bound (x : Orbit n) (h : x.inv = 0) :
    x.bad ≤ x.K ∧ (0 < n → starts x ∧ ends x) := by
  have hi := x.inv_zero.mp h
  have hc : ∀ i, x.Closed i := fun i j hj => by rw [hi]; exact hj
  have hg : x.gaps = 0 := by simp [Orbit.gaps,filter_eq_empty_iff,hc]
  refine ⟨by have := x.bad_le_add; omega,fun hn => ⟨⟨hn,hc 0,hi _,?_⟩,hn,hc _,hi _,?_⟩⟩
  · rw [x.first,hi]; simp
  · rw [x.last hn,Nat.sub_add_cancel hn]

theorem identity_terms (k n : ℕ) :
    idSlice N k n = (if k = 0 ∧ n = 0 then 1 else 0) ∧
    idSlice U k n = (if k = 0 ∧ n = 1 then 1 else 0) ∧
    idSlice V k n = (if k = 0 ∧ n = 0 then 1 else 0) ∧
    (k+1 < n → idSlice W k n = 0) := by
  by_cases he : k = 0
  · subst k
    obtain ⟨h1,h2,h3,h4⟩ := zero_terms n
    simp only [idSlice,h1,h2,h3,h4,true_and]
    split_ifs <;> simp_all
  simp only [he,false_and,ite_false,idSlice,slice,N,U,V,W,PowerSeries.coeff_mk,
    id_count, Nat.cast_eq_zero,card_eq_zero,filter_eq_empty_iff,mem_univ,true_implies]
  refine ⟨?_,?_,?_,?_⟩
  · rintro x ⟨⟨h,hk⟩,hi⟩
    by_cases hn : 0 < n
    · exact h 0 hn ((id_bound x hi).2 hn).1.2
    · simp [Orbit.K,show n = 0 by omega] at hk
      omega
  · rintro x ⟨⟨h,hk⟩,hi⟩
    have hn := h.1.1
    have h0 := ((id_bound x hi).2 hn).1.2
    have : n = 1 := by by_contra h'; exact h.2 0 (by omega) h0
    have hz : x.e 0 = 0 := ((x.clean_iff 0).mp h0).1
    simp [Orbit.K,this,hz] at hk; omega
  · rintro x ⟨⟨h,hk⟩,hi⟩
    have hl := ((id_bound x hi).2 (by omega)).2.2
    rw [Nat.add_sub_cancel] at hl
    have : n = 0 := by by_contra h'; exact h.2 n (by omega) (by omega) hl
    subst n
    have hz := ((x.clean_iff 0).mp h.1.2).1
    simp [Orbit.K,hz] at hk; omega
  · rintro hn x ⟨⟨h,hk⟩,hi⟩
    have := badW h
    have := (id_bound x hi).1; omega


namespace Orbit

variable (x : Orbit n)

def mir (n i : ℕ) := n-1-i

theorem mir_lt {i : ℕ} (h : i < n) : mir n i < n := by unfold mir; omega
theorem mir_mir {i : ℕ} (h : i < n) : mir n (mir n i) = i := by unfold mir; omega

theorem mir_inj : Set.InjOn (mir n) ↑(range n) := by
  intro i hi j hj he
  have := mem_range.mp hi; have := mem_range.mp hj
  unfold mir at he; omega

def flip : Orbit n :=
  pack n (fun i => mir n (x.b i)) (fun i => (x.A i).image (mir n))
    (fun _ hi _ hj h => x.inj (mir_inj (mem_range.mpr (x.lt hi)) (mem_range.mpr (x.lt hj)) h))
    (by
      intro i hi
      exact (card_image_iff.mpr (mir_inj.mono (x.bound _ hi))).trans (x.size _))
    (fun i _ => mem_image_of_mem _ (x.mem i))
    (by
      intro i _ a ha
      obtain ⟨hne,ha⟩ := mem_erase.mp ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem _ (x.step i (mem_erase.mpr ⟨fun e => hne (congrArg _ e),hb⟩)))
    (by
      intro i hi a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (mir_lt (mem_range.mp (x.bound _ hi hb))))

theorem flip_b {i : ℕ} (hi : i < n) : x.flip.b i = mir n (x.b i) := by
  simp [flip,pack,hi]

theorem flip_mem {i a : ℕ} (hi : i < n) (ha : a < n) :
    mir n a ∈ x.flip.A i ↔ a ∈ x.A i := by
  simp only [flip,pack,ite_eq_left hi,mem_image]
  constructor
  · rintro ⟨b,hb,he⟩
    rwa [← mir_inj (x.bound _ hi hb) (mem_range.mpr ha) he]
  · exact fun h => ⟨a,h,rfl⟩

theorem flip_flip : x.flip.flip = x := by
  apply ext
  · intro i
    by_cases hi : i < n
    · rw [flip_b _ hi,flip_b _ hi,mir_mir (x.lt hi)]
    · rw [tail _ _ (by omega),tail x _ (by omega)]
  · intro i
    by_cases hi : i < n
    · ext a
      by_cases ha : a < n
      · simpa only [mir_mir ha] using (x.flip.flip_mem hi (mir_lt ha)).trans (x.flip_mem hi ha)
      · exact iff_of_false (fun h => ha (mem_range.mp (x.flip.flip.bound i hi h)))
          (fun h => ha (mem_range.mp (x.bound i hi h)))
    · rw [rest _ _ (by omega),rest x _ (by omega)]

theorem flip_energy {i : ℕ} (hi : i < n) : x.flip.e i + x.e i = i := by
  let s := (x.A i).erase (x.b i)
  have h1 : {a ∈ x.flip.A i | x.flip.b i < a} =
      (s.filter (fun a => ¬x.b i < a)).image (mir n) := by
    ext a
    rw [mem_filter,x.flip_b hi,mem_image]
    constructor
    · rintro ⟨ha,hb⟩
      have hu := mem_range.mp (x.flip.bound i hi ha)
      have hm := (x.flip_mem hi (mir_lt hu)).mp (by rwa [mir_mir hu])
      have hv := x.lt hi
      exact ⟨mir n a,mem_filter.mpr ⟨mem_erase.mpr ⟨by unfold mir at *; omega,hm⟩,
        by unfold mir at *; omega⟩,mir_mir hu⟩
    · rintro ⟨b,hb,rfl⟩
      simp only [s,mem_filter,mem_erase] at hb
      have hu := mem_range.mp (x.bound i hi hb.1.2)
      exact ⟨(x.flip_mem hi hu).mpr hb.1.2,by have := x.lt hi; unfold mir; omega⟩
  have h2 : {a ∈ x.A i | x.b i < a} = s.filter (fun a => x.b i < a) := by
    ext a; simp [s]; grind
  unfold e
  rw [h1,h2,card_image_iff.mpr (mir_inj.mono
    ((filter_subset ..).trans ((erase_subset ..).trans (x.bound i hi)))),add_comm,
    card_filter_add_card_filter_not]
  simp [s,card_erase_of_mem (x.mem i),x.size]

theorem color_energy : x.flip.K + x.K = n.choose 2 := by
  rw [K,K,← sum_add_distrib,Nat.choose_two_right,← sum_range_id]
  exact sum_congr rfl fun i hi => x.flip_energy (mem_range.mp hi)


def rev : Orbit n :=
  pack n (fun i => x.flip.b (mir n i))
    (fun i => range n \ ((x.flip.A (mir n i)).erase (x.flip.b (mir n i))))
    (by
      intro i hi j hj he
      exact mir_inj (mem_range.mpr hi) (mem_range.mpr hj) (x.flip.inj he))
    (by
      intro i hi
      rw [card_sdiff_of_subset ((erase_subset ..).trans (x.flip.bound _ (mir_lt hi))),
        card_range, card_erase_of_mem (x.flip.mem _), x.flip.size]
      unfold mir; omega)
    (fun i hi => mem_sdiff.mpr ⟨mem_range.mpr (x.flip.lt (mir_lt hi)),by simp⟩)
    (by
      intro i hi a ha
      obtain ⟨hne,h⟩ := mem_erase.mp ha
      obtain ⟨ha,hna⟩ := mem_sdiff.mp h
      refine mem_sdiff.mpr ⟨ha,fun h' => hna (mem_erase.mpr ⟨hne,?_⟩)⟩
      rw [show mir n i = mir n (i+1)+1 by unfold mir; omega]
      exact x.flip.step _ h')
    (fun _ _ => sdiff_subset)

theorem rev_b {i : ℕ} (hi : i < n) : x.rev.b (mir n i) = mir n (x.b i) := by
  simp only [rev,pack,ite_eq_left (mir_lt hi),mir_mir hi,x.flip_b hi]

theorem rev_A {i : ℕ} (hi : i < n) :
    x.rev.A (mir n i) = range n \ ((x.flip.A i).erase (x.flip.b i)) := by
  simp only [rev,pack,ite_eq_left (mir_lt hi),mir_mir hi]

theorem rev_mem {i a : ℕ} (hi : i < n) (ha : a < n) :
    mir n a ∈ x.rev.A (mir n i) ↔ a = x.b i ∨ a ∉ x.A i := by
  rw [x.rev_A hi,mem_sdiff,mem_erase,x.flip_mem hi ha,x.flip_b hi]
  have h := mir_lt ha
  have h' : mir n a = mir n (x.b i) ↔ a = x.b i := by
    have := x.lt hi; unfold mir; omega
  simp [h,h']; tauto

theorem rev_rev : x.rev.rev = x := by
  apply ext
  · intro i
    by_cases hi : i < n
    · simpa only [mir_mir hi,x.rev_b hi,mir_mir (x.lt hi)] using x.rev.rev_b (mir_lt hi)
    · rw [tail _ _ (by omega),tail x _ (by omega)]
  · intro i
    by_cases hi : i < n
    · ext a
      by_cases ha : a < n
      · have hh := x.rev.rev_mem (mir_lt hi) (mir_lt ha)
        have he : mir n a = mir n (x.b i) ↔ a = x.b i := by
          have := x.lt hi; unfold mir; omega
        rw [mir_mir ha,mir_mir hi,x.rev_b hi,he,x.rev_mem hi ha] at hh
        by_cases h : a = x.b i
        · subst a; simp [x.mem] at hh ⊢; exact hh
        · simpa [h] using hh
      · exact iff_of_false (fun h => ha (mem_range.mp (x.rev.rev.bound i hi h)))
          (fun h => ha (mem_range.mp (x.bound i hi h)))
    · rw [rest _ _ (by omega),rest x _ (by omega)]

theorem rev_clean_of {i : ℕ} (hi : i < n) (hc : x.Clean i) : x.rev.Clean (mir n i) := by
  refine ⟨?_,by rw [x.rev_b hi,hc.2.1],?_⟩
  · intro j hj
    have hj' := mir_lt hi
    have h := x.rev_b (mir_lt (show j < n by omega))
    rw [mir_mir (by omega : j < n)] at h
    rw [h]
    have ht : i ≤ mir n j := by unfold mir at *; omega
    rcases eq_or_lt_of_le ht with e|lt
    · rw [← e,hc.2.1]
    · have := x.right hc.1 lt; unfold mir at *; omega
  · apply eq_of_subset_of_card_le _ (by rw [x.rev.size,card_range])
    intro a ha
    have hu := mem_range.mp (x.rev.bound _ (mir_lt hi) ha)
    have h := (x.rev_mem hi (mir_lt hu)).mp (by rwa [mir_mir hu])
    rw [hc.2.1,hc.2.2,mem_range] at h
    rw [mem_range]; unfold mir at *; omega

theorem rev_clean {i : ℕ} (hi : i < n) : x.rev.Clean (mir n i) ↔ x.Clean i := by
  refine ⟨fun h => ?_,x.rev_clean_of hi⟩
  simpa only [rev_rev,mir_mir hi] using x.rev.rev_clean_of (mir_lt hi) h

theorem rev_energy {i : ℕ} (hi : i < n) : x.rev.e (mir n i) + x.flip.e i = x.b i := by
  let s := (range n).filter fun a => x.flip.b i < a
  let t := (x.flip.A i).filter fun a => x.flip.b i < a
  have ht : t ⊆ s := fun a ha => mem_filter.mpr
    ⟨x.flip.bound _ hi (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have h : {a ∈ x.rev.A (mir n i) | x.rev.b (mir n i) < a} = s \ t := by
    ext a
    rw [x.rev_A hi,x.rev_b hi,← x.flip_b hi]
    simp only [s,t,mem_filter,mem_sdiff,mem_erase]; grind
  have hs : s = Ico (x.flip.b i + 1) n := by
    ext; simp [s,Nat.succ_le_iff,and_comm]
  change _ + t.card = _
  rw [e,h,card_sdiff_of_subset ht,Nat.sub_add_cancel (card_le_card ht),hs,Nat.card_Ico,
    x.flip_b hi]
  have := x.lt hi; unfold mir; omega

theorem rev_K : x.rev.K = x.K := by
  have hb : ∑ i ∈ range n, x.b i = n.choose 2 := by
    have hh := sum_image (s := range n) (f := id) (g := x.b) x.inj.injOn
    rw [x.image_all] at hh
    simpa [Nat.choose_two_right,sum_range_id] using hh.symm
  have he : x.rev.K + x.flip.K = n.choose 2 := by
    rw [K,K,← sum_range_reflect x.rev.e,← sum_add_distrib,← hb]
    exact sum_congr rfl fun i hi => x.rev_energy (mem_range.mp hi)
  have := x.color_energy
  omega

theorem inv_pairs :
    x.inv = ∑ i ∈ range n, ∑ j ∈ range n, if j < i ∧ x.b i < x.b j then 1 else 0 := by
  apply sum_congr rfl
  intro i hi
  rw [invAt,← card_filter]
  congr 1
  ext j
  have := mem_range.mp hi
  simp; omega

theorem rev_inv : x.rev.inv = x.inv := by
  rw [inv_pairs,inv_pairs,← sum_range_reflect
    (fun i => ∑ j ∈ range n, if j < i ∧ x.rev.b i < x.rev.b j then 1 else 0)]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  change (if mir n j < mir n i ∧ x.rev.b (mir n i) < x.rev.b (mir n j) then (1 : ℕ) else 0) = _
  rw [x.rev_b hi',x.rev_b hj']
  have := x.lt hi'; have := x.lt hj'
  unfold mir; split_ifs <;> omega

end Orbit

theorem color_symmetry (n k : ℕ) (hk : k ≤ n.choose 2) :
    Polynomial.eval 1 (a n k) = Polynomial.eval 1 (a n (n.choose 2-k)) := by
  simp only [a,P,count_coeff,Polynomial.eval_finsetSum,Polynomial.eval_pow,
    Polynomial.eval_X,one_pow,true_and]
  refine sum_bij (fun x _ => x.flip) ?_ (fun x _ y _ h => by
    simpa only [Orbit.flip_flip] using congrArg Orbit.flip h) ?_ (by intros; rfl)
  · intro x hx; have := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,by have := x.color_energy; omega⟩
  · intro x hx; have := (mem_filter.mp hx).2
    exact ⟨x.flip,mem_filter.mpr ⟨mem_univ _,by have := x.color_energy; omega⟩,x.flip_flip⟩

theorem reverse : U = PowerSeries.X * V := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul,U,PowerSeries.coeff_mk]
    simp [count,sum_filter,initial,ends]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,U,V,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
    have he (x : Orbit (n+1)) : terminal x.rev ↔ initial x := by
      simp only [terminal,initial,starts,ends,Nat.add_sub_cancel,Nat.succ_pos,true_and]
      have hh := x.rev_clean (show n < n+1 by omega)
      simp [mir] at hh
      rw [hh]
      apply and_congr_right
      intro _
      constructor
      · intro h i hi hc
        exact h _ (mir_lt (by omega)) (by unfold mir; omega) ((x.rev_clean (by omega)).mpr hc)
      · intro h i hi hp hc
        have hg := x.rev_clean (mir_lt hi)
        rw [mir_mir hi] at hg
        exact h _ (by unfold mir; omega) (hg.mp hc)
    unfold count
    refine sum_bij (fun x _ => x.rev) (fun x hx => mem_filter.mpr
      ⟨mem_univ _,(he x).mpr (mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro x _ y _ h; simpa only [rev_rev] using congrArg Orbit.rev h
    · intro x hx
      exact ⟨x.rev,mem_filter.mpr ⟨mem_univ _,(he x.rev).mp (by
        rw [rev_rev]; exact (mem_filter.mp hx).2)⟩,x.rev_rev⟩
    · intro x _; rw [weight,weight,rev_inv,rev_K]


/-! ## The maximal blocks. A code consists of two boundary choices and
one seven-valued choice per internal junction. -/

namespace Top

def Block (a t : ℕ) (x : Orbit n) :=
  ∀ i < n, x.Clean i ↔ i < a ∨ a+t ≤ i

def lo (p r : ℕ) := (range (p+2)).erase r
def hi (p s : ℕ) := insert s (range (p+1))

@[simp] lemma mem_lo {p r i : ℕ} : i ∈ lo p r ↔ i ≠ r ∧ i < p+2 := by simp [lo]
@[simp] lemma mem_hi {p s i : ℕ} : i ∈ hi p s ↔ i = s ∨ i < p+1 := by
  simp only [hi,mem_insert,mem_range]

abbrev Junction := {z : Fin 3 × Fin 3 // z.1.val+1 ≠ z.2.val}

lemma seven : Fintype.card Junction = 7 := by decide

abbrev Word (a b k : ℕ) := Fin (a+1) × (Fin k → Junction) × Fin (b+1)

variable {a b k : ℕ}

def hole (w : Word a b k) (j : ℕ) :=
  if j = 0 then w.1.val
  else if h' : j-1 < k then a + 2*(j-1) + (w.2.1 ⟨j-1,h'⟩).val.2.val else 0

def extra (w : Word a b k) (j : ℕ) :=
  a + 2*j + 1 + if h : j < k then (w.2.1 ⟨j,h⟩).val.1.val else w.2.2.val

lemma letter (w : Word a b k) {j : ℕ} (hj : j < k) :
    hole w (j+1) = a+2*j+(w.2.1 ⟨j,hj⟩).val.2.val ∧
    extra w j = a+2*j+1+(w.2.1 ⟨j,hj⟩).val.1.val := by simp [hole,extra,hj]

lemma hole_le (w : Word a b k) (j : ℕ) : hole w j ≤ a+2*j := by
  unfold hole; split
  · omega
  · split
    · rename_i h
      have := (w.2.1 ⟨j-1,h⟩).val.2.isLt; omega
    · omega

lemma extra_bounds (w : Word a b k) {j : ℕ} (hj : j ≤ k) :
    a+2*j < extra w j ∧ extra w j < a+2*(k+1)+b := by
  unfold extra; split
  · rename_i h
    have := (w.2.1 ⟨j,h⟩).val.1.isLt; omega
  · have := w.2.2.isLt; omega

lemma junction (w : Word a b k) {j : ℕ} (hj : j < k) :
    a+2*j ≤ hole w (j+1) ∧ extra w j < a+2*j+4 ∧ extra w j ≠ hole w (j+1) := by
  rw [(letter w hj).1,(letter w hj).2]
  have := (w.2.1 ⟨j,hj⟩).val.1.isLt
  have := (w.2.1 ⟨j,hj⟩).property
  omega

lemma word_ext {w v : Word a b k}
    (hr : ∀ j ≤ k, hole w j = hole v j) (hs : ∀ j ≤ k, extra w j = extra v j) : w = v := by
  apply Prod.ext
  · apply Fin.ext; simpa [hole] using hr 0 (by omega)
  apply Prod.ext
  · funext j
    have h1 := hr (j.val+1) j.isLt
    have h2 := hs j j.isLt.le
    rw [(letter w j.isLt).1,(letter v j.isLt).1] at h1
    rw [(letter w j.isLt).2,(letter v j.isLt).2] at h2
    exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_left_cancel h2))
      (Fin.ext (Nat.add_left_cancel h1)))
  · exact Fin.ext (Nat.add_left_cancel (show a+2*k+1+w.2.2.val = a+2*k+1+v.2.2.val by
      simpa [extra] using hs k le_rfl))

lemma make_word (r s : ℕ → ℕ) (hr : ∀ j ≤ k, r j ≤ a+2*j)
    (hs : ∀ j ≤ k, a+2*j < s j ∧ s j < a+2*(k+1)+b)
    (hj : ∀ j < k, a+2*j ≤ r (j+1) ∧ s j < a+2*j+4 ∧ s j ≠ r (j+1)) :
    ∃ w : Word a b k, ∀ j ≤ k, hole w j = r j ∧ extra w j = s j := by
  let letters : Fin k → Junction := fun j => by
    have := hj j j.isLt
    have := hr (j+1) j.isLt
    have := hs j j.isLt.le
    exact ⟨(⟨s j - (a+2*j+1),by omega⟩,⟨r (j+1) - (a+2*j),by omega⟩),by simp; omega⟩
  have := hr 0 (by omega)
  have := hs k le_rfl
  let w : Word a b k := (⟨r 0,by omega⟩,letters,⟨s k-(a+2*k+1),by omega⟩)
  refine ⟨w,fun j hj' => ⟨?_,?_⟩⟩
  · cases j with
    | zero => simp [hole,w]
    | succ j =>
      rw [(letter w (show j < k by omega)).1]
      simp only [w,letters]; have := hj j (by omega); omega
  · rcases lt_or_eq_of_le hj' with lt|rfl
    · rw [(letter w lt).2]; simp only [w,letters]; have := hs j lt.le; omega
    · simp [extra,w]; omega

def base (a k i : ℕ) := i < a ∨ a+2*(k+1) ≤ i

lemma cover (a k i : ℕ) : base a k i ∨
    ∃ j ≤ k, i = a+2*j ∨ i = a+2*j+1 := by
  by_cases h : base a k i
  · exact .inl h
  · unfold base at h; exact .inr ⟨(i-a)/2,by omega,by omega⟩

def row (a k i : ℕ) : ℕ :=
  if base a k i then i else if (i-a)%2 = 0 then i+1 else i-1

def sets (w : Word a b k) (i : ℕ) : Finset ℕ :=
  if base a k i then range (i+1)
  else if (i-a)%2 = 0 then lo i (hole w ((i-a)/2))
  else hi (i-1) (extra w ((i-a)/2))

lemma rows {j : ℕ} (hj : j ≤ k) :
    row a k (a+2*j) = a+2*j+1 ∧ row a k (a+2*j+1) = a+2*j := by
  unfold row base; split_ifs <;> omega

lemma cells (w : Word a b k) {j : ℕ} (hj : j ≤ k) :
    sets w (a+2*j) = lo (a+2*j) (hole w j) ∧
    sets w (a+2*j+1) = hi (a+2*j) (extra w j) := by
  unfold sets base
  simp only [ite_eq_right (show ¬(a+2*j < a ∨ a+2*(k+1) ≤ a+2*j) by omega),
    ite_eq_right (show ¬(a+2*j+1 < a ∨ a+2*(k+1) ≤ a+2*j+1) by omega),
    ite_eq_left (show (a+2*j-a)%2 = 0 by omega),
    ite_eq_right (show ¬(a+2*j+1-a)%2 = 0 by omega),
    show (a+2*j-a)/2 = j by omega,show (a+2*j+1-a)/2 = j by omega,Nat.add_sub_cancel,and_self]

lemma invol : Function.Involutive (row a k) := by
  intro i
  rcases cover a k i with h|⟨j,hj,rfl|rfl⟩
  · simp [row,h]
  · rw [(rows hj).1,(rows hj).2]
  · rw [(rows hj).2,(rows hj).1]

lemma bounds (i : ℕ) : row a k i ≤ i+1 ∧ i ≤ row a k i+1 := by
  unfold row; split_ifs <;> omega

lemma basic (w : Word a b k) {i : ℕ} (h : i < a+2*(k+1)+b) :
    (sets w i).card = i+1 ∧ row a k i ∈ sets w i ∧ sets w i ⊆ range (a+2*(k+1)+b) := by
  rcases cover a k i with he|⟨j,hj,rfl|rfl⟩
  · simp [sets,row,he,range_mono h]
  · rw [(cells w hj).1,(rows hj).1]
    have := hole_le w j
    refine ⟨?_,mem_lo.mpr (by omega),(erase_subset ..).trans (range_mono (by omega))⟩
    rw [lo,card_erase_of_mem (mem_range.mpr (by omega)),card_range]; omega
  · rw [(cells w hj).2,(rows hj).2]
    have := extra_bounds w hj
    refine ⟨?_,mem_hi.mpr (by omega),?_⟩
    · rw [hi,card_insert_of_notMem (by rw [mem_range]; omega),card_range]
    · intro z hz; rw [mem_hi] at hz; rw [mem_range]; omega

lemma chain (w : Word a b k) (ha : a ≤ 1) (hb : b ≤ 1) (i : ℕ) :
    (sets w i).erase (row a k i) ⊆ sets w (i+1) := by
  intro z hz
  rw [mem_erase] at hz
  rcases cover a k i with he|⟨j,hj,rfl|rfl⟩
  · simp only [sets,row,ite_eq_left he,mem_range] at hz
    have ht : base a k (i+1) := by unfold base at *; omega
    simp [sets,ht]; omega
  · rw [(cells w hj).1,(rows hj).1,mem_lo] at hz
    rw [(cells w hj).2,mem_hi]; omega
  · rw [(cells w hj).2,(rows hj).2,mem_hi] at hz
    rcases lt_or_eq_of_le hj with lt|rfl
    · rw [show a+2*j+1+1 = a+2*(j+1) by omega,(cells w (j := j+1) lt).1,mem_lo]
      have := junction w lt; omega
    · have hh : base a j (a+2*j+1+1) := by unfold base; omega
      simp only [sets,ite_eq_left hh,mem_range]
      have := extra_bounds w (show j ≤ j by omega)
      omega

def build (w : Word a b k) (ha : a ≤ 1) (hb : b ≤ 1) : Orbit (a+2*(k+1)+b) :=
  pack _ (row a k) (sets w) (fun _ _ _ _ h => invol.injective h)
    (fun _ h => (basic w h).1) (fun _ h => (basic w h).2.1)
    (fun i _ => chain w ha hb i) (fun _ h => (basic w h).2.2)


variable (ha : a ≤ 1) (hb : b ≤ 1) (w : Word a b k)

lemma build_b (i : ℕ) : (build w ha hb).b i = row a k i := by
  by_cases h : i < a+2*(k+1)+b
  · simp only [build,pack,ite_eq_left h]
  · have he : base a k i := by unfold base; omega
    rw [tail _ _ (by omega),row,ite_eq_left he]

lemma build_A (i : ℕ) : (build w ha hb).A i = sets w i := by
  by_cases h : i < a+2*(k+1)+b
  · simp only [build,pack,ite_eq_left h]
  · have he : base a k i := by unfold base; omega
    rw [rest _ _ (by omega),sets,ite_eq_left he]

lemma build_block : Block a (2*(k+1)) (build w ha hb) := by
  intro i _
  rw [Clean,build_b,build_A]
  change _ ↔ base a k i
  by_cases he : base a k i
  · refine iff_of_true ⟨?_,by simp [row,he],by simp [sets,he]⟩ he
    intro j hj; rw [build_b]
    rcases lt_or_eq_of_le hj with lt|rfl
    · have := bounds (a := a) (k := k) j; omega
    · simp [row,he]
  · refine iff_of_false (fun h => ?_) he
    have := h.2.1
    unfold row at this; split_ifs at this <;> omega

lemma stats (i : ℕ) :
    (build w ha hb).e i = (if row a k i < i then 1 else 0) ∧
    (build w ha hb).invAt i = (if row a k i < i then 1 else 0) := by
  simp only [e,invAt,build_b,build_A]
  have hzero : i ≤ row a k i →
      {j ∈ range i | row a k i < row a k j}.card = 0 := by
    intro hle
    rw [card_eq_zero,filter_eq_empty_iff]
    intro j hj; have := mem_range.mp hj
    have := bounds (a := a) (k := k) j; omega
  rcases cover a k i with he|⟨j,hj,rfl|rfl⟩
  · have hh : row a k i = i := by simp [row,he]
    rw [hzero hh.ge,hh,sets,ite_eq_left he]
    simp [filter_eq_empty_iff]
  · have hh := (rows (a := a) hj).1
    rw [hzero (by omega),hh,(cells w hj).1]
    simp [filter_eq_empty_iff,lo]; intros; omega
  · have h1 : {z ∈ sets w (a+2*j+1) | row a k (a+2*j+1) < z} = {extra w j} := by
      rw [(cells w hj).2,(rows hj).2]
      ext z
      simp only [mem_filter,mem_hi,mem_singleton]
      have := extra_bounds w hj; omega
    have h2 : {z ∈ range (a+2*j+1) | row a k (a+2*j+1) < row a k z} = {a+2*j} := by
      rw [(rows hj).2]
      ext z
      simp only [mem_filter,mem_range,mem_singleton]
      constructor
      · intro h; have := bounds (a := a) (k := k) z; omega
      · rintro rfl; rw [(rows hj).1]; omega
    rw [h1,h2,(rows hj).2]; simp

lemma total : (build w ha hb).K = k+1 ∧ (build w ha hb).inv = k+1 := by
  have he : (range (a+2*(k+1)+b)).filter (fun i => row a k i < i) =
      (range (k+1)).image (fun j => a+2*j+1) := by
    ext i
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hi,h⟩
      rcases cover a k i with he|⟨j,hj,rfl|rfl⟩
      · simp [row,he] at h
      · rw [(rows hj).1] at h; omega
      · exact ⟨j,by omega,rfl⟩
    · rintro ⟨j,hj,rfl⟩; rw [(rows (Nat.le_of_lt_succ hj)).2]; omega
  have hh := congrArg Finset.card he
  rw [card_filter,card_image_of_injective _ (by intro i j h; dsimp at h; omega),card_range] at hh
  simp only [K,inv,fun i => (stats ha hb w i).1,fun i => (stats ha hb w i).2,hh,and_self]

lemma unique {v : Word a b k} (h : build w ha hb = build v ha hb) : w = v := by
  have he (i : ℕ) : sets w i = sets v i := by rw [← build_A ha hb,h,build_A]
  apply word_ext
  · intro j hj
    have hh := he (a+2*j)
    rw [(cells w hj).1,(cells v hj).1] at hh
    have := Finset.ext_iff.mp hh (hole w j)
    simp only [mem_lo] at this
    have := hole_le w j; omega
  · intro j hj
    have hh := he (a+2*j+1)
    rw [(cells w hj).2,(cells v hj).2] at hh
    have hh' : extra w j ∈ hi (a+2*j) (extra v j) := hh ▸ mem_hi.mpr (.inl rfl)
    have he := mem_hi.mp hh'
    have := extra_bounds w hj; omega


lemma single_hole {S : Finset ℕ} {m : ℕ} (hs : S ⊆ range (m+1)) (hc : S.card = m)
    (hm : m ∈ S) : ∃ r < m, S = (range (m+1)).erase r := by
  have h : (range (m+1) \ S).card = 1 := by
    rw [card_sdiff_of_subset hs,card_range,hc]; omega
  obtain ⟨r,hr⟩ := card_eq_one.mp h
  have h' : r ∈ range (m+1) \ S := by rw [hr]; simp
  obtain ⟨hr',hne⟩ := mem_sdiff.mp h'
  have hne' : r ≠ m := by rintro rfl; contradiction
  refine ⟨r,by have := mem_range.mp hr'; omega,?_⟩
  apply eq_of_subset_of_card_le
  · intro z hz
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hs hz⟩
  · rw [card_erase_of_mem hr',card_range,hc]; omega

lemma single_extra {x : Orbit n} {p : ℕ} (hp : p < n) (he : x.e p = 1) :
    ∃ s, x.b p < s ∧ s < n ∧ (x.A p).erase s ⊆ range (x.b p+1) ∧
      s ∈ x.A p ∧ ((x.A p).erase s).card = p := by
  obtain ⟨s,hs⟩ := card_eq_one.mp he
  have hm : s ∈ (x.A p).filter (fun z => x.b p < z) := by rw [hs]; simp
  obtain ⟨hm,hgt⟩ := mem_filter.mp hm
  refine ⟨s,hgt,mem_range.mp (x.bound _ hp hm),?_,hm,?_⟩
  · intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    rw [mem_range]
    by_contra! h
    have hh : z ∈ (x.A p).filter (fun z => x.b p < z) := mem_filter.mpr ⟨hz,by omega⟩
    rw [hs,mem_singleton] at hh; contradiction
  · rw [card_erase_of_mem hm,x.size,Nat.add_sub_cancel]

variable {x : Orbit (a+2*(k+1)+b)}

lemma saturated (hx : Block a (2*(k+1)) x) (hk : x.K = k+1) :
    x.bad = 2*x.K := by
  rw [hk,bad_interval x (a := a) (b := a+2*(k+1)) (by omega)
    (by intro i h; rw [hx i h]; omega)]
  omega

include ha in
lemma pairwise (hx : Block a (2*(k+1)) x) (hk : x.K = k+1) {j : ℕ} (hj : j ≤ k) :
    ¬x.Closed (a+2*j) := by
  have ht := saturated hx hk
  induction j with
  | zero =>
    intro hc
    rcases x.equality ht (show a+2*0 < _ by omega) with he|he|he
    · have := (hx _ (by omega)).mp he; omega
    · exact he.1 hc
    · exact he.2.1 ((hx _ (by omega)).mpr (.inl (by omega))).1
  | succ j ih =>
    have hp := (x.swap ht (by omega) (ih (by omega))).2.2.2.2.2.1
    intro hc
    rcases x.equality ht (show a+2*j.succ < _ by omega) with he|he|he
    · have := (hx _ (by omega)).mp he; omega
    · exact he.1 hc
    · exact he.2.1 (by rwa [show a+2*j.succ-1 = a+2*j+1 by omega])

include ha in
lemma extract_pair (hx : Block a (2*(k+1)) x) (hk : x.K = k+1) {j : ℕ} (hj : j ≤ k) :
    ∃ r s, r ≤ a+2*j ∧ (a+2*j < s ∧ s < a+2*(k+1)+b) ∧
      x.A (a+2*j) = lo (a+2*j) r ∧ x.A (a+2*j+1) = hi (a+2*j) s := by
  obtain ⟨hp,h1,h2,h3,h4,_⟩ :=
    x.swap (saturated hx hk) (by omega) (pairwise ha hx hk hj)
  have hs : x.A (a+2*j) ⊆ range (a+2*j+1+1) := by
    intro z hz
    have := (x.e_zero _).mp h3 z hz
    rw [mem_range]; omega
  obtain ⟨r,hr,he⟩ := single_hole hs (x.size _) (h1 ▸ x.mem _)
  obtain ⟨s,hs,hs',hsub,hmem,hcard⟩ := single_extra hp h4
  rw [h2] at hsub
  have hf := eq_of_subset_of_card_le hsub (by rw [card_range,hcard])
  exact ⟨r,s,by omega,⟨by omega,hs'⟩,he,by rw [hi,← hf,insert_erase hmem]⟩

include ha hb in
lemma onto (hx : Block a (2*(k+1)) x) (hk : x.K = k+1) :
    ∃ w : Word a b k, build w ha hb = x := by
  have hav : ∀ j, ∃ r s, j ≤ k →
      r ≤ a+2*j ∧ (a+2*j < s ∧ s < a+2*(k+1)+b) ∧
      x.A (a+2*j) = lo (a+2*j) r ∧ x.A (a+2*j+1) = hi (a+2*j) s := by
    intro j
    by_cases hj : j ≤ k
    · obtain ⟨r,s,h⟩ := extract_pair ha hx hk hj
      exact ⟨r,s,fun _ => h⟩
    · exact ⟨0,0,fun h => (hj h).elim⟩
  choose r s hrs using hav
  have sw (j : ℕ) (hj : j ≤ k) := x.swap (saturated hx hk) (by omega) (pairwise ha hx hk hj)
  have junctions : ∀ j < k, a+2*j ≤ r (j+1) ∧ s j < a+2*j+4 ∧ s j ≠ r (j+1) := by
    intro j hj
    have hs := x.step (a+2*j+1)
    rw [(hrs j hj.le).2.2.2,(sw j hj.le).2.2.1,
      show a+2*j+1+1 = a+2*(j+1) by omega,(hrs (j+1) hj).2.2.1] at hs
    have hl := (hrs j hj.le).2.1.1
    have hh := mem_lo.mp (hs (mem_erase.mpr ⟨by omega,mem_hi.mpr (.inl (rfl : s j = _))⟩))
    refine ⟨?_,by omega,hh.1⟩
    by_contra! he
    have := mem_lo.mp (hs (show r (j+1) ∈ (hi (a+2*j) (s j)).erase (a+2*j) from mem_erase.mpr ⟨by omega,mem_hi.mpr (.inr (by omega))⟩))
    exact this.1 rfl
  obtain ⟨u,hu⟩ := make_word r s (fun j hj => (hrs j hj).1)
    (fun j hj => (hrs j hj).2.1) junctions
  refine ⟨u,?_⟩
  have stdrow (i : ℕ) (he : base a k i) : x.b i = i ∧ x.A i = range (i+1) := by
    by_cases hi : i < a+2*(k+1)+b
    · exact ((hx i hi).mpr he).2
    · exact ⟨x.tail i (by omega),x.rest i (by omega)⟩
  apply Orbit.ext
  · intro i; rw [build_b]
    rcases cover a k i with he|⟨j,hj,rfl|rfl⟩
    · rw [row,ite_eq_left he,(stdrow i he).1]
    · rw [(rows hj).1,(sw j hj).2.1]
    · rw [(rows hj).2,(sw j hj).2.2.1]
  · intro i; rw [build_A]
    rcases cover a k i with he|⟨j,hj,rfl|rfl⟩
    · rw [sets,ite_eq_left he,(stdrow i he).2]
    · rw [(cells u hj).1,(hu j hj).1,(hrs j hj).2.2.1]
    · rw [(cells u hj).2,(hu j hj).2,(hrs j hj).2.2.2]

include ha hb in
theorem enumerate (p : Orbit (a+2*(k+1)+b) → Prop)
    (hp : ∀ x, p x ↔ Block a (2*(k+1)) x) :
    (count p).coeff (k+1) = ((a+1 : ℕ) : R) * (7:R)^k * ((b+1 : ℕ) : R) *
      Polynomial.X^(k+1) := by
  rw [count_coeff]
  have he : (∑ _w : Word a b k, (Polynomial.X : R)^(k+1)) =
      ((a+1 : ℕ) : R) * (7:R)^k * ((b+1 : ℕ) : R) * Polynomial.X^(k+1) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [Word,Fintype.card_prod,Fintype.card_fun,seven,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  rw [← he]
  symm
  refine sum_bij (fun u _ => build u ha hb) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _,(hp _).mpr (build_block ha hb u),(total ha hb u).1⟩
  · intro u _ v _ h; exact unique ha hb u h
  · intro y hy
    obtain ⟨h,h'⟩ := (mem_filter.mp hy).2
    obtain ⟨u,hu⟩ := onto ha hb ((hp _).mp h) h'
    exact ⟨u,mem_univ _,hu⟩
  · intro u _; rw [(total ha hb u).2]

end Top


private theorem at_top {a b k m : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hm : m = a+2*(k+1)+b) (p : Orbit m → Prop)
    (hp : ∀ x, p x ↔ Top.Block a (2*(k+1)) x) :
    (count p).coeff (k+1) = ((a+1 : ℕ) : R) * (7:R)^k * ((b+1 : ℕ) : R) *
      Polynomial.X^(k+1) := by
  subst m; exact Top.enumerate ha hb p hp

theorem top_blocks (k : ℕ) (hk : 1 ≤ k) :
    slice N k (2*k) = (7:R)^(k-1) * Polynomial.X^k ∧
    slice U k (2*k+1) = 2 * (7:R)^(k-1) * Polynomial.X^k ∧
    slice V k (2*k) = 2 * (7:R)^(k-1) * Polynomial.X^k ∧
    slice W k (2*k+1) = 4 * (7:R)^(k-1) * Polynomial.X^k := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [slice,N,U,V,W,PowerSeries.coeff_mk,Nat.add_sub_cancel]
    refine ⟨?_,?_,?_,?_⟩
    · rw [at_top (a := 0) (b := 0) (by decide) (by decide) (by omega) noneClean]
      · norm_num
      · intro x; unfold noneClean Top.Block
        exact forall_congr' fun i => forall_congr' fun hi => by simp [hi.not_ge]
    · rw [at_top (a := 0) (b := 1) (by decide) (by decide) (by omega) initial]
      · push_cast; ring
      · intro x; simp only [initial,ends,Top.Block,Nat.add_sub_cancel,Nat.succ_pos,true_and]
        constructor
        · rintro ⟨hl,h⟩ i hi
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
          · simp [h _ lt,lt.not_ge]
          · simp [hl]
        · intro h
          exact ⟨(h _ (by omega)).mpr (.inr (by omega)),fun i hi hc => by
            have := (h i (by omega)).mp hc; omega⟩
    · rw [at_top (a := 1) (b := 0) (by decide) (by decide) (by omega) terminal]
      · push_cast; ring
      · intro x; simp only [terminal,starts,Top.Block,Nat.succ_pos,true_and]
        constructor
        · rintro ⟨hl,h⟩ i hi
          by_cases he : i = 0
          · subst i; simp [hl]
          · simp [h i hi (by omega),show ¬ i < 1 by omega,show ¬ 1+2*(k+1) ≤ i by omega]
        · intro h
          exact ⟨(h 0 (by omega)).mpr (.inl (by omega)),fun i hi he hc => by
            have := (h i hi).mp hc; omega⟩
    · rw [at_top (a := 1) (b := 1) (by decide) (by decide) (by omega) middle]
      · push_cast; ring
      · intro x
        simp only [middle,starts,ends,Top.Block,Nat.succ_pos,true_and,Nat.add_sub_cancel]
        constructor
        · rintro ⟨hf,hl,_,h⟩ i hi
          by_cases he : i = 0
          · subst i; simp [hf]
          by_cases ht : i = 2*(k+1)+1
          · subst i; exact iff_of_true hl (.inr (by omega))
          · simp [h i (by omega) (by omega),show ¬ i < 1 by omega,show ¬ 1+2*(k+1) ≤ i by omega]
        · intro h
          exact ⟨(h 0 (by omega)).mpr (.inl (by omega)),(h _ (by omega)).mpr (.inr (by omega)),
            by omega,fun i hi he hc => by have := (h i (by omega)).mp hc; omega⟩


/-! ## Identity row. The missing lower color propagates forward, and
the excess higher color is the reflected version of the same binary rule. -/
namespace Identity

variable {k : ℕ}
abbrev Bits (k : ℕ) := Fin k → Bool

def run (f : Bits k) : ℕ → ℕ
  | 0 => 0
  | j+1 => if h : j < k then if f ⟨j,h⟩ then j+1 else run f j else 0

lemma small (f : Bits k) (j : ℕ) : run f j ≤ j := by
  induction j with
  | zero => simp [run]
  | succ j ih => rw [run]; split_ifs <;> omega

lemma step (f : Bits k) {j : ℕ} (h : j < k) :
    run f (j+1) = j+1 ∨ run f (j+1) = run f j := by
  rw [run,dite_eq_left h]
  split <;> simp

lemma run_inj {f g : Bits k} (he : ∀ j ≤ k, run f j = run g j) : f = g := by
  funext j
  have h := he (j.val+1) j.isLt
  simp only [run,dite_eq_left j.isLt] at h
  have := small f j; have := small g j
  cases hf : f j <;> cases hg : g j <;> simp [hf,hg] at h ⊢ <;> omega

lemma run_surj (r : ℕ → ℕ) (hz : r 0 = 0)
    (h : ∀ j < k, r (j+1) = j+1 ∨ r (j+1) = r j) :
    ∃ f : Bits k, ∀ j ≤ k, run f j = r j := by
  let f : Bits k := fun j => decide (r (j+1) = j+1)
  refine ⟨f,fun j hj => ?_⟩
  induction j with
  | zero => simp [run,hz]
  | succ j ih =>
    rw [run,dite_eq_left (show j < k by omega),ih (by omega)]
    simp only [f,decide_eq_true_eq]
    have := h j hj
    split <;> omega

abbrev Code (k : ℕ) := Bits k × Bits k

def high (g : Bits k) (j : ℕ) := k+2-run g (k-j)

lemma big (g : Bits k) {j : ℕ} (hj : j ≤ k) :
    j+1 < high g j ∧ high g j < k+3 := by
  unfold high; have := small g (k-j); omega

lemma back (g : Bits k) {j : ℕ} (hj : j < k) :
    high g j = j+2 ∨ high g j = high g (j+1) := by
  have h := step g (show k-(j+1) < k by omega)
  rw [show k-(j+1)+1 = k-j by omega] at h
  unfold high; omega

def inner (r s j : ℕ) := insert s ((range (j+2)).erase r)
@[simp] theorem inner_mem {r s j z : ℕ} :
    z ∈ inner r s j ↔ z = s ∨ z ≠ r ∧ z < j+2 := by simp only [inner,mem_insert,mem_erase,mem_range]

def sets (c : Code k) (i : ℕ) :=
  if 0 < i ∧ i < k+2 then inner (run c.1 (i-1)) (high c.2 (i-1)) (i-1) else range (i+1)

variable (c : Code k)

lemma cell {j : ℕ} (hj : j ≤ k) :
    sets c (j+1) = inner (run c.1 j) (high c.2 j) j := by
  rw [sets,ite_eq_left (by omega),Nat.add_sub_cancel]

lemma basic {i : ℕ} (h : i < k+3) :
    (sets c i).card = i+1 ∧ i ∈ sets c i ∧ sets c i ⊆ range (k+3) := by
  by_cases he : 0 < i ∧ i < k+2
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hj : j ≤ k := by omega
    rw [cell c hj]
    have := small c.1 j
    have := big c.2 hj
    refine ⟨?_,inner_mem.mpr (by omega),?_⟩
    · rw [inner,card_insert_of_notMem (by rw [mem_erase,mem_range]; omega),
        card_erase_of_mem (mem_range.mpr (by omega)),card_range]; omega
    · intro z hz; rw [inner_mem] at hz; rw [mem_range]; omega
  · rw [sets,ite_eq_right he]; exact ⟨card_range _,by simp,range_mono h⟩

lemma chain (i : ℕ) (h : i+1 < k+3) : (sets c i).erase i ⊆ sets c (i+1) := by
  intro z hz; rw [mem_erase] at hz
  cases i with
  | zero => simp [sets] at hz
  | succ j =>
    rw [cell c (by omega : j ≤ k),inner_mem] at hz
    by_cases hj : j < k
    · rw [cell c (by omega : j+1 ≤ k),inner_mem]
      have := step c.1 hj; have := back c.2 hj
      have := small c.1 j; have := big c.2 hj.le; omega
    · rw [sets,ite_eq_right (by omega),mem_range]
      have := big c.2 (show j ≤ k by omega); omega

def build : Orbit (k+3) := pack _ id (sets c) (fun _ _ _ _ h => h)
  (fun _ h => (basic c h).1) (fun _ h => (basic c h).2.1)
  (chain c) (fun _ h => (basic c h).2.2)

lemma row (i : ℕ) : (build c).b i = i := by simp [build,pack]

lemma active {j : ℕ} (hj : j ≤ k) :
    (build c).A (j+1) = inner (run c.1 j) (high c.2 j) j := by
  simp only [build,pack,ite_eq_left (by omega : j+1 < k+3),cell c hj]

lemma unit {j : ℕ} (hj : j ≤ k) : (build c).e (j+1) = 1 := by
  rw [Orbit.e,active c hj,row,card_eq_one]
  refine ⟨high c.2 j,?_⟩
  ext z; simp only [mem_filter,inner_mem,mem_singleton]
  have := big c.2 hj; omega

lemma sum_inside (x : Orbit (k+3)) (hm : middle x) :
    x.K = ∑ j ∈ range (k+1), x.e (j+1) := by
  have h := hm.2.1.2
  rw [show k+3-1 = k+2 by omega] at h
  rw [Orbit.K,sum_range_succ,sum_range_succ',((x.clean_iff _).mp hm.1.2).1,
    ((x.clean_iff _).mp h).1,add_zero,add_zero]

lemma valid : (middle (build c) ∧ (build c).K = k+1) ∧ (build c).inv = 0 := by
  have hi := (build c).inv_zero.mpr (row c)
  obtain ⟨hf,hl⟩ := (id_bound _ hi).2 (by omega)
  have hm : middle (build c) := by
    refine ⟨hf,hl,by omega,?_⟩
    rintro (_|j) hj hp hc
    · omega
    · have := ((build c).clean_iff _).mp hc
      rw [unit c (by omega : j ≤ k)] at this
      omega
  refine ⟨⟨hm,?_⟩,hi⟩
  rw [sum_inside _ hm]
  exact (sum_congr rfl (g := fun _ => 1) fun j hj =>
    unit c (Nat.le_of_lt_succ (mem_range.mp hj))).trans (by simp)

lemma params {r s u v j : ℕ} (hr : r ≤ j) (hs : j+1 < s)
    (he : inner r s j = inner u v j) (_hv : j+1 < v) : r = u ∧ s = v := by
  have he' := Finset.ext_iff.mp he r
  simp only [inner_mem] at he'
  have h : s = v := by
    have hh : s ∈ inner u v j := he ▸ inner_mem.mpr (.inl rfl)
    rw [inner_mem] at hh; omega
  refine ⟨?_,h⟩
  by_contra hn
  exact (he'.mpr (.inr ⟨hn,by omega⟩)).elim (fun e => by omega) (fun e => e.1 rfl)

lemma inj : Function.Injective (@build k) := by
  intro c d h
  have he (j : ℕ) (hj : j ≤ k) :=
    params (small c.1 j) (big c.2 hj).1
      (show inner (run c.1 j) (high c.2 j) j = inner (run d.1 j) (high d.2 j) j by
        rw [← active c hj,h,active d hj]) (big d.2 hj).1
  refine Prod.ext (run_inj (fun j hj => (he j hj).1)) (run_inj ?_)
  intro j hj
  have h' := (he (k-j) (by omega)).2
  unfold high at h'
  rw [show k-(k-j) = j by omega] at h'
  have := small c.2 j; have := small d.2 j; omega


variable {x : Orbit (k+3)}

lemma each (hm : middle x) (hk : x.K = k+1) (hi : x.inv = 0)
    {j : ℕ} (hj : j ≤ k) : x.e (j+1) = 1 := by
  have hle : ∀ j ∈ range (k+1), 1 ≤ x.e (j+1) := by
    intro t ht
    have := mem_range.mp ht
    by_contra! hz
    apply hm.2.2.2 (t+1) (by omega) (by omega)
    exact (x.clean_iff _).mpr ⟨by omega,fun i he => by rw [x.inv_zero.mp hi]; exact he⟩
  have he : ∑ _j ∈ range (k+1), (1 : ℕ) = ∑ j ∈ range (k+1), x.e (j+1) := by
    rw [← sum_inside x hm,hk]; simp
  exact ((sum_eq_sum_iff_of_le hle).mp he j (mem_range.mpr (by omega))).symm

lemma onto (hm : middle x) (hk : x.K = k+1) (hi : x.inv = 0) :
    ∃ c : Code k, build c = x := by
  have hr := x.inv_zero.mp hi
  have hf : ∀ j, ∃ r s, j ≤ k →
      r ≤ j ∧ j+1 < s ∧ s < k+3 ∧ x.A (j+1) = inner r s j := by
    intro j
    by_cases hj : j ≤ k
    · obtain ⟨s,hs,hs',hsub,hmem,hcard⟩ :=
        Top.single_extra (by omega) (each hm hk hi hj)
      rw [hr] at hs hsub
      have hm' : j+1 ∈ x.A (j+1) := by simpa only [hr] using x.mem (j+1)
      obtain ⟨r,hr',he⟩ := Top.single_hole hsub hcard (mem_erase.mpr ⟨by omega,hm'⟩)
      exact ⟨r,s,fun _ => ⟨by omega,hs,hs',by rw [inner,← he,insert_erase hmem]⟩⟩
    · exact ⟨0,0,fun h => (hj h).elim⟩
  choose r s hrs using hf
  have hstep : ∀ j < k, (r (j+1) = j+1 ∨ r (j+1) = r j) ∧
      (s j = j+2 ∨ s j = s (j+1)) := by
    intro j hj
    have h := x.step (j+1)
    rw [hr,(hrs j hj.le).2.2.2,(hrs (j+1) hj).2.2.2] at h
    have := hrs j hj.le
    have := hrs (j+1) hj
    constructor
    · by_contra! he
      have hh := inner_mem.mp (h (show r (j+1) ∈ _ from mem_erase.mpr
        ⟨he.1,inner_mem.mpr (.inr ⟨he.2,by omega⟩)⟩))
      omega
    · have hh := inner_mem.mp (h (show s j ∈ _ from mem_erase.mpr
        ⟨by omega,inner_mem.mpr (.inl rfl)⟩))
      omega
  obtain ⟨f,hf⟩ := run_surj (k := k) r (by have := hrs 0 (by omega); omega)
    (fun j hj => (hstep j hj).1)
  obtain ⟨g,hg⟩ := run_surj (k := k) (fun i => k+2-s (k-i)) (by
    simp only [Nat.sub_zero]; have := hrs k le_rfl; omega) (by
      intro j hj
      have he := (hstep (k-(j+1)) (by omega)).2
      rw [show k-(j+1)+1 = k-j by omega] at he
      omega)
  have hg' : ∀ j ≤ k, high g j = s j := by
    intro j hj
    rw [high,hg _ (by omega),show k-(k-j) = j by omega]
    have := hrs j hj; omega
  refine ⟨(f,g),?_⟩
  apply Orbit.ext
  · intro i; rw [row,hr]
  · intro i
    by_cases he : 0 < i ∧ i < k+2
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hj : j ≤ k := by omega
      rw [active _ hj,(hrs j hj).2.2.2]; simp only [hf _ hj,hg' _ hj]
    · by_cases hz : i = 0
      · subst i; rw [first,first,row,hr]
      · by_cases hl : i = k+2
        · subst i
          exact ((valid (f,g)).1.1.2.1.2.2.2).trans hm.2.1.2.2.2.symm
        · rw [rest _ _ (by omega),rest _ _ (by omega)]

theorem number (k : ℕ) :
    (univ.filter fun x : Orbit (k+3) => (middle x ∧ x.K = k+1) ∧ x.inv = 0).card = 4^k := by
  have h : (univ.filter fun x : Orbit (k+3) => (middle x ∧ x.K = k+1) ∧ x.inv = 0) =
      univ.image (@build k) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨⟨hm,hk⟩,hi⟩; exact onto hm hk hi
    · rintro ⟨c,rfl⟩; exact valid c
  rw [h,card_image_of_injective _ inj,card_univ]
  simp [Code,Bits,Fintype.card_fun,← mul_pow]

end Identity

theorem identity_top (k : ℕ) (hk : 1 ≤ k) : idSlice W k (k+1) = 4^(k-1) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [idSlice,slice,W,PowerSeries.coeff_mk,id_count,Identity.number]
    simp


/-! ## Unit energy -/

theorem endpoints3 (x : Orbit 3) (hm : middle x) : x.inv = 0 := by
  have h0 : x.b 0 = 0 := hm.1.2.2.1
  have h2 : x.b 2 = 2 := hm.2.1.2.2.1
  rw [x.inv_zero]
  intro i
  by_cases hi : i < 3
  · have := x.lt hi
    have : x.b i = x.b 0 ↔ i = 0 := x.inj.eq_iff
    have : x.b i = x.b 2 ↔ i = 2 := x.inj.eq_iff
    omega
  · exact x.tail _ (by omega)

theorem unit_three (x : Orbit 3) :
    middle x ∧ x.K = 1 ↔ x = Identity.build (k := 0) (fun _ => false,fun _ => false) := by
  constructor
  · rintro ⟨hm,hk⟩
    obtain ⟨c,hc⟩ := Identity.onto (k := 0) hm hk (endpoints3 _ hm)
    rw [← hc]; congr 1; exact Subsingleton.elim _ _
  · rintro rfl; exact (Identity.valid _).1

theorem unit_four (x : Orbit 4) :
    middle x ∧ x.K = 1 ↔ ∃! w : Top.Word 1 1 0, Top.build w le_rfl le_rfl = x := by
  have hb : middle x ↔ Top.Block 1 (2*(0+1)) x := by
    simp only [middle,starts,ends,Top.Block]
    simp
    constructor
    · rintro ⟨hf,hl,h⟩ i hi
      interval_cases i <;> simp [hf,hl,h 1 (by decide) (by decide),h 2 (by decide) (by decide)]
    · intro h
      refine ⟨(h 0 (by decide)).mpr (.inl rfl),(h 3 (by decide)).mpr (.inr le_rfl),?_⟩
      intro i hi hp hc; have := (h i (by omega)).mp hc; omega
  constructor
  · rintro ⟨hm,hk⟩
    obtain ⟨w,hw⟩ := Top.onto (a := 1) (b := 1) (k := 0) le_rfl le_rfl (hb.mp hm) hk
    exact ⟨w,hw,fun v hv => Top.unique le_rfl le_rfl v (hv.trans hw.symm)⟩
  · rintro ⟨w,rfl,_⟩
    exact ⟨hb.mpr (Top.build_block _ _ _),(Top.total _ _ _).1⟩

theorem unit_sizes (x : Orbit n) (hm : middle x) (hk : x.K = 1) : n = 3 ∨ n = 4 := by
  have hn := hm.2.2.1
  cases n with
  | zero => omega
  | succ n =>
    have := badW hm; have := x.defect_bound
    by_cases he : n = 1
    · subst n
      have hz := ((x.clean_iff _).mp hm.1.2).1
      have ho : x.e 1 = 0 := ((x.clean_iff _).mp hm.2.1.2).1
      simp [Orbit.K,sum_range_succ,hz,ho] at hk
    · omega

theorem unit_initial_size (x : Orbit n) (hu : initial x) (hk : x.K = 1) : n = 3 := by
  have := badU hu; have := x.defect_bound; have := hu.1.1
  by_contra he
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl|rfl
  · have hz : x.e 0 = 0 := ((x.clean_iff _).mp hu.1.2).1
    simp [Orbit.K,hz] at hk
  · have h1 : x.b 1 = 1 := hu.1.2.2.1
    have h0 : x.b 0 = 0 := by
      have := x.lt (show 0 < 2 by decide)
      have : x.b 0 ≠ x.b 1 := x.inj.ne (by decide); omega
    exact hu.2 0 (by decide) ⟨by intro j hj; rw [show j = 0 by omega,h0],h0,by
      rw [x.first,h0]; simp⟩

theorem unit_terms (n : ℕ) :
    slice W 1 n = (if n = 2 then 1 else 0) + (if n = 3 then 4*Polynomial.X else 0) ∧
    slice U 1 n = (if n = 3 then 2*Polynomial.X else 0) ∧
    slice V 1 n = (if n = 2 then 2*Polynomial.X else 0) := by
  obtain ⟨_,hu,_,hw⟩ := top_blocks 1 le_rfl
  have u (i : ℕ) : slice U 1 i = (if i = 3 then 2*Polynomial.X else 0) := by
    by_cases h : i = 3
    · subst i; norm_num at hu ⊢; exact hu
    · rw [ite_eq_right h,slice,U,PowerSeries.coeff_mk]
      exact count_vanish fun x hh hk => h (unit_initial_size x hh hk)
  refine ⟨?_,u n,?_⟩
  · by_cases h : n = 3
    · subst n; norm_num at hw ⊢; exact hw
    by_cases h2 : n = 2
    · subst n
      rw [slice,W,PowerSeries.coeff_mk,count_coeff]
      simp only [unit_three]
      simp [sum_filter,(Identity.valid _).2]
    · rw [ite_eq_right h2,ite_eq_right h,add_zero,slice,W,PowerSeries.coeff_mk]
      exact count_vanish fun x hm hk => by have := unit_sizes x hm hk; omega
  · have hh := u (n+1)
    rw [slice,reverse,PowerSeries.coeff_succ_X_mul] at hh
    simpa [slice] using hh


namespace Small

abbrev Code := (p : Equiv.Perm (Fin 3)) × {z : Fin 3 // z ≠ p 1}

def bottom (c : Code) (i : ℕ) : ℕ := if h : i < 3 then (c.1 ⟨i,h⟩).val else i

lemma blt (c : Code) {i : ℕ} (hi : i < 3) : bottom c i < 3 := by
  rw [bottom,dite_eq_left hi]; exact Fin.isLt _

def sets (c : Code) (i : ℕ) : Finset ℕ :=
  if i = 0 then {bottom c 0}
  else if i = 1 then (range 3).erase c.2.val.val else range 3

def build (c : Code) : Orbit 3 :=
  pack 3 (bottom c) (sets c)
    (by
      intro i hi j hj he
      simp only [bottom,dite_eq_left hi,dite_eq_left hj] at he
      exact congrArg Fin.val (c.1.injective (Fin.ext he)))
    (by
      intro i hi
      have h : c.2.val.val ∈ range 3 := mem_range.mpr c.2.val.isLt
      interval_cases i <;> simp [sets,card_erase_of_mem h])
    (by
      intro i hi
      have h : bottom c 1 ≠ c.2.val.val := fun he => c.2.property (Fin.ext he.symm)
      interval_cases i <;> simp [sets,h,blt c (show 1 < 3 by decide),blt c (show 2 < 3 by decide)])
    (by
      intro i hi
      have : i < 2 := by omega
      interval_cases i
      · simp [sets]
      · exact (erase_subset ..).trans (erase_subset ..))
    (by
      intro i hi
      interval_cases i
      · exact singleton_subset_iff.mpr (mem_range.mpr (blt c (by decide)))
      · exact erase_subset ..
      · exact Subset.rfl)

lemma row (c : Code) (i : Fin 3) : (build c).b i = (c.1 i).val := by
  simp only [build,pack,bottom,ite_eq_left i.isLt,dite_eq_left i.isLt]

lemma middleA (c : Code) : (build c).A 1 = (range 3).erase c.2.val.val := by
  simp [build,pack,sets]

lemma injective : Function.Injective build := by
  intro c d he
  have hp : c.1 = d.1 := by
    ext i; rw [← row,he,row]
  obtain ⟨p,a⟩ := c
  obtain ⟨q,b⟩ := d
  change p = q at hp
  subst q
  have h := congrArg (fun x => x.A 1) he
  change (build ⟨p,a⟩).A 1 = (build ⟨p,b⟩).A 1 at h
  rw [middleA,middleA] at h
  have h' : a.val.val = b.val.val := by
    by_contra hn
    have hm : a.val.val ∈ (range 3).erase b.val.val :=
      mem_erase.mpr ⟨hn,mem_range.mpr a.val.isLt⟩
    rw [← h] at hm
    exact notMem_erase _ _ hm
  exact congrArg (Sigma.mk p) (Subtype.ext (Fin.ext h'))

lemma onto : Function.Surjective build := by
  intro x
  have hs := x.bound 1 (by decide)
  have hc : (range 3 \ x.A 1).card = 1 := by
    rw [card_sdiff_of_subset hs,card_range,x.size]
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  have hm : z ∈ range 3 \ x.A 1 := by rw [hz]; simp
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hm
  have hb : z ≠ x.b 1 := fun e => hn (e.symm ▸ x.mem 1)
  let c : Code := ⟨x.perm,⟨⟨z,mem_range.mp hr⟩,fun h => hb (congrArg Fin.val h)⟩⟩
  have he : ∀ i < 3, (build c).b i = x.b i := fun i hi => row c ⟨i,hi⟩
  refine ⟨c,?_⟩
  apply Orbit.ext
  · intro i; by_cases hi : i < 3
    · exact he i hi
    · rw [tail _ _ (by omega),tail _ _ (by omega)]
  · intro i
    by_cases hi : i < 3
    · interval_cases i
      · rw [first,first,he _ (by decide)]
      · rw [middleA]
        change (range 3).erase z = x.A 1
        symm
        apply eq_of_subset_of_card_le
        · intro a ha; exact mem_erase.mpr ⟨by rintro rfl; contradiction,hs ha⟩
        · rw [card_erase_of_mem hr,card_range,x.size]
      · exact ((build c).last (by decide)).trans (x.last (by decide)).symm
    · rw [rest _ _ (by omega),rest _ _ (by omega)]

theorem twelve : Fintype.card (Orbit 3) = 12 := by
  rw [← Fintype.card_congr (Equiv.ofBijective build ⟨injective,onto⟩)]
  simp [Code,Fintype.card_sigma,Fintype.card_subtype_compl,Fintype.card_perm]
  decide

end Small


def unmarked (n : ℕ) : Polynomial ℤ := (P n).map (Polynomial.evalRingHom (1 : ℤ))

theorem P_degree (n : ℕ) : (P n).natDegree ≤ n.choose 2 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  exact count_vanish fun x _ h => by have := x.color_energy; omega

theorem P_zero : P 0 = 1 := by
  have h := P_degree 0
  rw [Polynomial.as_sum_range_C_mul_X_pow' (P 0) (n := 1) (by simpa using Nat.lt_succ_of_le h)]
  simp [P_constant]

theorem unmarked_expansion (n : ℕ) :
    unmarked n = ∑ i ∈ range (n.choose 2+1), Polynomial.C (Polynomial.eval 1 (a n i)) *
        Polynomial.X^i := by
  rw [unmarked,Polynomial.as_sum_range_C_mul_X_pow' (P n) (Nat.lt_succ_of_le (P_degree n))]
  simp [a,Polynomial.map_sum]

theorem unmarked_total (n : ℕ) :
    Polynomial.eval 1 (unmarked n) = (Fintype.card (Orbit n) : ℤ) := by
  simp [unmarked,P,count,weight,Polynomial.map_sum,Polynomial.map_monomial,
    Polynomial.eval_finsetSum,Polynomial.eval_monomial]

theorem small_polynomials :
    P 0 = 1 ∧ unmarked 1 = 1 ∧ unmarked 2 = 1 + Polynomial.X ∧
      unmarked 3 = 1 + 5*Polynomial.X + 5*Polynomial.X^2 + Polynomial.X^3 := by
  have hz (n : ℕ) : Polynomial.eval 1 (a n 0) = 1 := by simp [a,P_constant]
  refine ⟨P_zero,?_,?_,?_⟩
  · rw [unmarked_expansion]; simp [hz]
  · have h : Polynomial.eval 1 (a 2 1) = 1 := (color_symmetry 2 0 (by decide)).symm.trans (hz 2)
    rw [unmarked_expansion,show Nat.choose 2 2 = 1 by decide]
    simp [sum_range_succ,hz,h]
  · have h : Polynomial.eval 1 (a 3 3) = 1 := (color_symmetry 3 0 (by decide)).symm.trans (hz 3)
    have hh : Polynomial.eval 1 (a 3 1) = Polynomial.eval 1 (a 3 2) := color_symmetry 3 1 (by decide)
    have ht := unmarked_total 3
    rw [Small.twelve,unmarked_expansion,show Nat.choose 3 2 = 3 by decide] at ht
    simp [sum_range_succ,hz,h,hh] at ht
    have hv : Polynomial.eval 1 (a 3 2) = 5 := by omega
    rw [unmarked_expansion,show Nat.choose 3 2 = 3 by decide]
    simp [sum_range_succ,hz,h,hh,hv]


/-! ## The active-set bijection

An unordered slot is exactly the data left by interchanging the two top
dots in a gap. Slot 0 is before the first bottom, slot n after the last.
The two count conditions below impose top--bottom--top directly, without
reference to a state or to a transition.
-/

def width (n i : ℕ) :=
  if n = 0 ∨ n < i then 0 else if i = 0 ∨ i = n then 1 else 2

def tops (s : ℕ → Finset ℕ) (m a : ℕ) : ℕ :=
  ∑ t ∈ range m, if a ∈ s t then 1 else 0

theorem tops_succ (s : ℕ → Finset ℕ) (m a : ℕ) :
    tops s (m+1) a = tops s m a + if a ∈ s m then 1 else 0 :=
  sum_range_succ _ _

structure DotOrbit (n : ℕ) where
  b : ℕ → ℕ
  inj : Function.Injective b
  tail : ∀ i, n ≤ i → b i = i
  lt : ∀ i < n, b i < n
  slot : ℕ → Finset ℕ
  bound : ∀ i, slot i ⊆ range n
  size : ∀ i, (slot i).card = width n i
  before : ∀ j < n, tops slot (j+1) (b j) = 1
  total : ∀ j < n, tops slot (n+1) (b j) = 2

namespace DotOrbit

variable (y : DotOrbit n)

theorem color {a : ℕ} (ha : a < n) : ∃ j < n, y.b j = a := by
  have hs : (range n).image y.b = range n := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
      exact mem_range.mpr (y.lt _ (mem_range.mp ht))
    · rw [card_image_of_injective _ y.inj]
  have hm := mem_range.mpr ha
  rw [← hs] at hm
  simpa using hm

def B (i : ℕ) := (range i).image y.b

def state (i : ℕ) : Finset ℕ :=
  (range n).filter fun a => tops y.slot (i+1) a = (if a ∈ y.B i then 1 else 0) + 1

theorem in_B (i j : ℕ) : y.b j ∈ y.B i ↔ j < i := by
  simp [B,y.inj.eq_iff]

theorem balance {i j : ℕ} (hi : i < n) (hj : j < n) :
    tops y.slot (i+1) (y.b j) = (if j < i then 1 else 0) +
      if y.b j ∈ y.state i then 1 else 0 := by
  have hm : Monotone (fun m => tops y.slot m (y.b j)) := by
    intro a b h; exact sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; omega)
  have h1 := y.before j hj
  have h2 := y.total j hj
  have hu : tops y.slot (i+1) (y.b j) ≤ tops y.slot (n+1) (y.b j) := hm (by omega)
  simp only [state,mem_filter,mem_range,y.lt _ hj,true_and,in_B]
  by_cases h : j < i
  · have : tops y.slot (j+1) (y.b j) ≤ tops y.slot (i+1) (y.b j) := hm (by omega)
    split_ifs <;> omega
  · have : tops y.slot (i+1) (y.b j) ≤ tops y.slot (j+1) (y.b j) := hm (by omega)
    split_ifs <;> omega

theorem present {i : ℕ} (hi : i < n) : y.b i ∈ y.state i := by
  simp [state,y.lt _ hi,y.before i hi,in_B]

theorem start (_hn : 0 < n) : y.state 0 = y.slot 0 := by
  ext a
  by_cases ha : a < n
  · simp [state,B,tops_succ,show tops y.slot 0 a = 0 by simp [tops],ha]
  · exact iff_of_false (fun h => ha (mem_range.mp (mem_filter.mp h).1))
      (fun h => ha (mem_range.mp (y.bound 0 h)))

theorem change {i : ℕ} (hi : i+1 < n) :
    y.state (i+1) = (y.state i).erase (y.b i) ∪ y.slot (i+1) ∧
    Disjoint ((y.state i).erase (y.b i)) (y.slot (i+1)) := by
  have diff (j : ℕ) (hj : j < n) := by
    have h := tops_succ y.slot (i+1) (y.b j)
    rw [y.balance hi hj,y.balance (show i < n by omega) hj] at h
    exact h
  constructor
  · ext a
    rw [mem_union,mem_erase]
    by_cases ha : a < n
    · obtain ⟨j,hj,rfl⟩ := y.color ha
      have h := diff j hj
      rw [Ne,y.inj.eq_iff]
      by_cases he : j = i
      · subst j
        simp [y.present (by omega : i < n)] at h
        simp; split_ifs at h <;> grind
      · have h' : j < i+1 ↔ j < i := by omega
        rw [show (if j < i+1 then 1 else 0 : ℕ) = (if j < i then 1 else 0) by
          simp [h']] at h
        simp only [he,not_false_eq_true,true_and]
        split_ifs at h <;> grind
    · have h (t : ℕ) : a ∉ y.state t := fun e => ha (mem_range.mp (mem_filter.mp e).1)
      have h' : a ∉ y.slot (i+1) := fun e => ha (mem_range.mp (y.bound _ e))
      simp [h,h']
  · rw [disjoint_left]
    intro a ha hs
    obtain ⟨j,hj,rfl⟩ := y.color (mem_range.mp (y.bound _ hs))
    obtain ⟨hne,hm⟩ := mem_erase.mp ha
    have he : j ≠ i := fun e => hne (congrArg _ e)
    have h := diff j hj
    simp only [ite_eq_left hs,ite_eq_left hm] at h
    split_ifs at h <;> omega

theorem size_state {i : ℕ} (hi : i < n) : (y.state i).card = i+1 := by
  induction i with
  | zero => rw [y.start hi,y.size,width]; split_ifs <;> omega
  | succ i ih =>
    rw [(y.change hi).1,card_union_of_disjoint (y.change hi).2,
      card_erase_of_mem (y.present (by omega : i < n)),ih (by omega),y.size,width]
    rw [ite_eq_right (show ¬(n = 0 ∨ n < i+1) by omega),
      ite_eq_right (show ¬(i+1 = 0 ∨ i+1 = n) by omega)]
    rw [Nat.add_sub_cancel]

def decode : Orbit n :=
  Orbit.pack _ y.b y.state (fun _ _ _ _ h => y.inj h) (fun _ h => y.size_state h)
    (fun _ h => y.present h) (fun _ h => by rw [(y.change h).1]; exact subset_union_left)
    (fun _ _ => filter_subset ..)

theorem decode_b (i : ℕ) : y.decode.b i = y.b i := by
  by_cases h : i < n
  · simp [decode,pack,h]
  · rw [y.decode.tail _ (by omega),y.tail _ (by omega)]

theorem decode_A {i : ℕ} (hi : i < n) : y.decode.A i = y.state i := by
  simp [decode,pack,hi]

theorem finish (hn : 0 < n) : y.slot n = {y.b (n-1)} := by
  have h := y.total (n-1) (by omega)
  have hb := y.before (n-1) (by omega)
  rw [Nat.sub_add_cancel hn] at hb
  rw [tops_succ,hb] at h
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (by split_ifs at h <;> grind))
    (by rw [y.size,card_singleton,width]; split_ifs <;> omega)

end DotOrbit

namespace Orbit

variable (x : Orbit n)

def slot (i : ℕ) : Finset ℕ :=
  if n = 0 ∨ n < i then ∅
  else if i = 0 then {x.b 0} else if i = n then {x.b (n-1)} else x.pair (i-1)

theorem slot_gap {i : ℕ} (hi : i+1 < n) : x.slot (i+1) = x.pair i := by
  rw [slot,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    Nat.add_sub_cancel]

theorem tally {i j : ℕ} (hi : i < n) (_hj : j < n) :
    tops x.slot (i+1) (x.b j) = (if j < i then 1 else 0) +
      if x.b j ∈ x.A i then 1 else 0 := by
  induction i with
  | zero =>
    rw [x.first]
    rw [tops_succ]; simp [tops,slot,show n ≠ 0 by omega]
  | succ i ih =>
    rw [tops_succ,x.slot_gap hi,ih (by omega),(x.transition i).1]
    simp only [mem_union,mem_erase,Ne,x.inj.eq_iff]
    have hd : x.b j ∈ x.pair i → x.b j ∉ (x.A i).erase (x.b i) :=
      fun h => disjoint_left.mp (x.transition i).2.2 h
    rw [mem_erase,Ne,x.inj.eq_iff] at hd
    have hm : j = i → x.b j ∈ x.A i := by rintro rfl; exact x.mem _
    split_ifs <;> grind

def encode : DotOrbit n where
  b := x.b
  inj := x.inj
  tail := x.tail
  lt _ h := x.lt h
  slot := x.slot
  bound i := by
    unfold slot
    split_ifs
    · exact empty_subset _
    · exact singleton_subset_iff.mpr (mem_range.mpr (x.lt (by omega)))
    · exact singleton_subset_iff.mpr (mem_range.mpr (x.lt (by omega)))
    · exact (sdiff_subset).trans (x.bound _ (by omega))
  size i := by
    unfold slot width
    have hp := (x.transition (i-1)).2.1
    split_ifs <;> simp [hp] <;> omega
  before j hj := by rw [x.tally hj hj]; simp [x.mem]
  total j hj := by
    have hn : 0 < n := by omega
    have he := x.tally (show n-1 < n by omega) hj
    rw [Nat.sub_add_cancel hn,x.last hn] at he
    rw [tops_succ,he]
    simp only [slot,ite_eq_right (show ¬(n = 0 ∨ n < n) by omega),
      ite_eq_right (show n ≠ 0 by omega),ite_eq_left (rfl : n = n),
      mem_singleton,x.inj.eq_iff,mem_range,ite_eq_left (x.lt hj)]
    rcases lt_or_eq_of_le (show j ≤ n-1 by omega) with h|h
    · simp [h,x.inj.ne h.ne]
    · simp [h]

theorem decode_encode : x.encode.decode = x := by
  apply Orbit.ext
  · exact x.encode.decode_b
  · intro i
    by_cases hi : i < n
    · rw [DotOrbit.decode_A _ hi]
      ext a
      by_cases ha : a < n
      · obtain ⟨j,hj,rfl⟩ := x.encode.color ha
        change x.b j ∈ x.encode.state i ↔ x.b j ∈ x.A i
        have h : (if j < i then 1 else 0 : ℕ) + (if x.b j ∈ x.encode.state i then 1 else 0) =
            (if j < i then 1 else 0) + if x.b j ∈ x.A i then 1 else 0 :=
          (x.encode.balance hi hj).symm.trans (x.tally hi hj)
        split_ifs at h <;> grind
      · exact iff_of_false (fun h => ha (mem_range.mp (mem_filter.mp h).1))
          (fun h => ha (mem_range.mp (x.bound _ hi h)))
    · rw [rest _ _ (by omega),rest x _ (by omega)]

end Orbit


namespace DotOrbit

@[ext] theorem ext {x y : DotOrbit n} (hb : ∀ i, x.b i = y.b i)
    (ht : ∀ i, x.slot i = y.slot i) : x = y := by
  cases x; cases y; congr <;> exact funext (by assumption)

theorem encode_decode (y : DotOrbit n) : y.decode.encode = y := by
  apply ext
  · exact y.decode_b
  · intro i
    change y.decode.slot i = y.slot i
    by_cases he : n = 0 ∨ n < i
    · have hz := y.size i
      rw [width,ite_eq_left he,card_eq_zero] at hz
      rw [Orbit.slot,ite_eq_left he,hz]
    have hn : 0 < n := by omega
    by_cases h0 : i = 0
    · subst i
      rw [Orbit.slot,ite_eq_right he,ite_eq_left rfl,← y.decode.first,y.decode_A hn,y.start hn]
    by_cases ht : i = n
    · subst i
      rw [Orbit.slot,ite_eq_right he,ite_eq_right h0,ite_eq_left rfl,y.finish hn,y.decode_b]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hj : j+1 < n := by omega
    rw [y.decode.slot_gap hj,Orbit.pair,y.decode_A hj,y.decode_A (by omega : j < n),
      y.decode_b,(y.change hj).1]
    have hd := (y.change hj).2
    ext a
    simp only [mem_sdiff,mem_union]
    have : a ∈ (y.state j).erase (y.b j) → a ∉ y.slot (j+1) := fun h => disjoint_left.mp hd h
    tauto

/-- The running top count minus the running bottom count is the active indicator. -/
theorem running (y : DotOrbit n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    tops y.slot (i+1) (y.b j) - (if y.b j ∈ y.B i then 1 else 0) =
      if y.b j ∈ y.decode.A i then 1 else 0 := by
  rw [y.decode_A hi,y.balance hi hj]; simp only [y.in_B,Nat.add_sub_cancel_left]

theorem energy (y : DotOrbit n) {i : ℕ} (hi : i < n) :
    y.decode.e i = ∑ a ∈ range n, if y.b i < a then
      tops y.slot (i+1) a - (if a ∈ y.B i then 1 else 0) else 0 := by
  have hs : (y.decode.A i).filter (fun a => y.decode.b i < a) =
      (range n).filter (fun a => y.b i < a ∧ a ∈ y.decode.A i) := by
    ext a
    simp only [mem_filter,mem_range,y.decode_b]
    exact ⟨fun h => ⟨mem_range.mp (y.decode.bound _ hi h.1),h.2,h.1⟩,
      fun h => ⟨h.2.2,h.2.1⟩⟩
  rw [Orbit.e,hs,card_filter]
  apply sum_congr rfl
  intro a ha
  obtain ⟨j,hj,rfl⟩ := y.color (mem_range.mp ha)
  rw [running y hi hj,ite_and]

end DotOrbit

def activeEquiv (n : ℕ) : DotOrbit n ≃ Orbit n where
  toFun := DotOrbit.decode
  invFun := Orbit.encode
  left_inv := DotOrbit.encode_decode
  right_inv := Orbit.decode_encode


/-- The only ordering data lost by using unordered slots. -/
def Orders (y : DotOrbit n) := ∀ i : Fin (n-1), Fin 2 ≃ ↥(y.slot (i.val+1))

def orderAt (y : DotOrbit n) (i : Fin (n-1)) : Fin 2 ≃ ↥(y.slot (i.val+1)) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,y.size,width]
    have := i.isLt
    rw [ite_eq_right (show ¬(n = 0 ∨ n < i.val+1) by omega),
        ite_eq_right (show ¬(i.val+1 = 0 ∨ i.val+1 = n) by omega)])

def orderEquiv (y : DotOrbit n) : Orders y ≃ (Fin (n-1) → Equiv.Perm (Fin 2)) where
  toFun f i := (f i).trans (orderAt y i).symm
  invFun f i := (f i).trans (orderAt y i)
  left_inv f := by funext i; ext z; simp
  right_inv f := by funext i; ext z; simp

theorem order_count (y : DotOrbit n) : Nat.card (Orders y) = 2^(n-1) := by
  rw [Nat.card_congr (orderEquiv y),Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  rfl

abbrev Triangle (n : ℕ) := (y : DotOrbit n) × Orders y

def interchange (n : ℕ) : Setoid (Triangle n) := Setoid.ker Sigma.fst

def orbitEquiv (n : ℕ) : Quotient (interchange n) ≃ Orbit n where
  toFun := Quotient.lift (fun p : Triangle n => p.1.decode)
    (fun _ _ h => congrArg DotOrbit.decode h)
  invFun x := Quotient.mk _ ⟨x.encode,orderAt x.encode⟩
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro p
    exact Quotient.sound (show p.1.decode.encode = p.1 from p.1.encode_decode)
  right_inv x := x.decode_encode

abbrev pieces (d m : ℕ) :=
  {l : Orbit (d+1) // l.Clean d} × {r : Orbit (m+1) // r.Clean 0}

def join {d m : ℕ} (p : pieces d m) : {x : Orbit (d+m+1) // x.Clean d} :=
  ⟨Orbit.glue p.1.val p.2.val p.1.property p.2.property,
    (Orbit.clean_left p.1.property p.2.property le_rfl).mpr p.1.property⟩

def gluingEquiv (d m : ℕ) : pieces d m ≃ {x : Orbit (d+m+1) // x.Clean d} :=
  Equiv.ofBijective join (by
    constructor
    · intro p q he
      have hh := Orbit.glue_inj (ha := p.1.property) (hb := p.2.property)
        (hc := q.1.property) (hf := q.2.property) (congrArg Subtype.val he)
      exact Prod.ext (Subtype.ext hh.1) (Subtype.ext hh.2)
    · intro y
      obtain ⟨l,r,hl,hr,h⟩ := Orbit.glue_surj y.val y.property
      exact ⟨(⟨l,hl⟩,⟨r,hr⟩),Subtype.ext h⟩)

/-- Division in the length-adic ring, whose coefficient ring is not a field. -/
theorem renewal_fraction : F = N + U*V*Ring.inverse (1-W) := by
  obtain ⟨w,hw⟩ := renewal.1
  have h := renewal.2
  rw [← hw] at h ⊢
  rw [Ring.inverse_unit,← h,mul_assoc,Units.mul_inv,mul_one]
  ring

theorem unit_cardinalities :
    (univ.filter fun x : Orbit 3 => middle x ∧ x.K = 1).card = 1 ∧
    (univ.filter fun x : Orbit 4 => middle x ∧ x.K = 1).card = 4 := by
  constructor
  · rw [card_eq_one]
    refine ⟨Identity.build (k := 0) (fun _ => false,fun _ => false),?_⟩
    ext x; simp [unit_three]
  · have he : (univ.filter fun x : Orbit 4 => middle x ∧ x.K = 1) =
        univ.image (fun w : Top.Word 1 1 0 => Top.build w le_rfl le_rfl) := by
      ext x
      simp only [mem_filter,mem_univ,true_and,unit_four,mem_image]
      exact ⟨fun h => h.exists,fun ⟨w,hw⟩ =>
        ⟨w,hw,fun v hv => Top.unique le_rfl le_rfl v (hv.trans hw.symm)⟩⟩
    have hin : Function.Injective (fun w : Top.Word 1 1 0 => Top.build w le_rfl le_rfl) :=
      fun u _ h => Top.unique le_rfl le_rfl u h
    rw [he,card_image_of_injective _ hin,card_univ]
    simp [Top.Word,Fintype.card_fun]


theorem zero_coeff (n : ℕ) :
    slice N 0 n = (1 : Q).coeff n ∧ slice U 0 n = (Polynomial.X : Q).coeff n ∧
    slice V 0 n = (1 : Q).coeff n ∧ slice W 0 n = (Polynomial.X : Q).coeff n := by
  obtain ⟨hn,hu,hv,hw⟩ := zero_terms n
  simp [hn,hu,hv,hw,Polynomial.coeff_one,Polynomial.coeff_X,eq_comm]

theorem unit_coeff (n : ℕ) :
    slice W 1 n = (Polynomial.X^2 + Polynomial.C (4*Polynomial.X : R) * Polynomial.X^3).coeff n ∧
    slice U 1 n = (Polynomial.C (2*Polynomial.X : R) * Polynomial.X^3).coeff n ∧
    slice V 1 n = (Polynomial.C (2*Polynomial.X : R) * Polynomial.X^2).coeff n := by
  obtain ⟨hw,hu,hv⟩ := unit_terms n
  rw [hw,hu,hv,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X_pow]
  simp [eq_comm]

/-- Multiplication by the number of independent top-pair orders restores
the unnormalized dot count. -/
theorem normalization (n : ℕ) :
    (∑ x : Orbit n, (Nat.card (Orders x.encode) : Q) * weight x) =
      2^(n-1) * P n := by
  simp [order_count,P,count,mul_sum]

theorem coeff_F (n k : ℕ) : slice F k n = a n k := by
  rw [slice,F,PowerSeries.coeff_mk,a]

theorem moved_iff {x : Orbit n} (h : x.bad = 2*x.K) (i : ℕ) (hi : i < n) :
    x.b i ≠ i ↔ ¬x.Clean i := by
  constructor
  · exact fun hn hc => hn hc.2.1
  · intro hn
    rcases x.equality h hi with hc|hs|hs
    · contradiction
    · omega
    · omega

/-- Complete gluing statement, including the two copies of the shared index. -/
theorem gluing (d m : ℕ) (p : pieces d m) :
    let x := (gluingEquiv d m p).val
    x.K = p.1.val.K + p.2.val.K ∧ x.inv = p.1.val.inv + p.2.val.inv ∧
    (∀ i ≤ d, x.Clean i ↔ p.1.val.Clean i) ∧
    (∀ j ≤ m, x.Clean (d+j) ↔ p.2.val.Clean j) :=
  ⟨(glue_stats p.1.property p.2.property).1,(glue_stats p.1.property p.2.property).2,
    fun _ hi => clean_left p.1.property p.2.property hi,
    fun j _ => clean_right p.1.property p.2.property j⟩


instance dotFinite (n : ℕ) : Fintype (DotOrbit n) := Fintype.ofEquiv _ (activeEquiv n).symm

instance ordersFinite {n : ℕ} (y : DotOrbit n) : Fintype (Orders y) :=
  Fintype.ofEquiv _ (orderEquiv y).symm

theorem ordered_polynomial (n : ℕ) :
    (∑ t : Triangle n, weight t.1.decode) = 2^(n-1) * P n := by
  rw [Fintype.sum_sigma]
  have h (y : DotOrbit n) : Fintype.card (Orders y) = 2^(n-1) := by
    rw [← Nat.card_eq_fintype_card,order_count]
  simp only [sum_const,card_univ,h,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_sum]
  have he : (∑ y : DotOrbit n, weight y.decode) = ∑ x : Orbit n, weight x :=
    (activeEquiv n).sum_comp weight
  rw [he]; simp [P,count]


/-- Every nonclean index belongs to one of the two sides of an adjacent
transposition. The local description is sufficient as well as necessary. -/
def Paired (x : Orbit n) := ∀ i < n, x.Clean i ∨
    (i+1 < n ∧ x.b i = i+1 ∧ x.b (i+1) = i ∧ x.e i = 0 ∧ x.e (i+1) = 1) ∨
    (0 < i ∧ x.b (i-1) = i ∧ x.b i = i-1 ∧ x.e (i-1) = 0 ∧ x.e i = 1)

theorem equality_iff (x : Orbit n) : x.bad = 2*x.K ↔ Paired x := by
  constructor
  · intro h i hi
    rcases x.equality h hi with hc|h'|⟨hp,_,hs⟩
    · exact .inl hc
    · exact .inr (.inl h'.2)
    · exact .inr (.inr ⟨hp,hs⟩)
  · intro hp
    have hs : ∑ i ∈ range n, x.e (x.b i) = x.K := by
      have he := sum_image (s := range n) (f := x.e) (g := x.b) x.inj.injOn
      rw [x.image_all] at he
      exact he.symm
    rw [Orbit.bad,card_filter,two_mul,← hs]
    conv_rhs => lhs; rw [hs,Orbit.K]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rcases hp i (mem_range.mp hi) with hc|⟨_,hb,_,he,he'⟩|⟨hi',_,hb,he',he⟩
    · simp [hc,hc.2.1,((x.clean_iff i).mp hc).1]
    · have hn : ¬ x.Clean i := fun hc => by have := hc.2.1; omega
      rw [ite_eq_left hn,hb,he,he']
    · have hn : ¬ x.Clean i := fun hc => by have := hc.2.1; omega
      rw [ite_eq_left hn,hb,he,he']

/-- The coefficient of energy k, collected as a polynomial in length z.
The uniform bound 2k+1 accommodates all four block conventions. -/
def lengthPoly (f : Series) (k : ℕ) : Q :=
  ∑ i ∈ range (2*k+2), Polynomial.monomial i (slice f k i)

def IsBlock (f : Series) : Prop := f = N ∨ f = U ∨ f = V ∨ f = W

theorem length_coeff {f : Series} (hf : IsBlock f) (k n : ℕ) :
    (lengthPoly f k).coeff n = slice f k n := by
  rw [lengthPoly,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial,sum_ite_eq',mem_range]
  split
  · rfl
  · have h1 := (degrees k n).1 (by omega)
    have h2 := (degrees k n).2 (by omega)
    rcases hf with rfl|rfl|rfl|rfl
    · exact h1.1.symm
    · exact h2.1.symm
    · exact h1.2.symm
    · exact h2.2.symm

theorem polynomial_degrees (k : ℕ) :
    (lengthPoly N k).natDegree ≤ 2*k ∧ (lengthPoly V k).natDegree ≤ 2*k ∧
    (lengthPoly U k).natDegree ≤ 2*k+1 ∧ (lengthPoly W k).natDegree ≤ 2*k+1 ∧
    ((lengthPoly W k).map (Polynomial.evalRingHom (0 : ℤ))).natDegree ≤ k+1 := by
  have hN : IsBlock N := .inl rfl
  have hU : IsBlock U := .inr (.inl rfl)
  have hV : IsBlock V := .inr (.inr (.inl rfl))
  have hW : IsBlock W := .inr (.inr (.inr rfl))
  simp only [Polynomial.natDegree_le_iff_coeff_eq_zero,Polynomial.coeff_map,
    length_coeff hN,length_coeff hV,length_coeff hU,length_coeff hW]
  exact ⟨fun n hn => ((degrees k n).1 hn).1, fun n hn => ((degrees k n).1 hn).2,
    fun n hn => ((degrees k n).2 hn).1, fun n hn => ((degrees k n).2 hn).2,
    fun n hn => (identity_terms k n).2.2.2 hn⟩

theorem block_polynomials :
    lengthPoly N 0 = 1 ∧ lengthPoly V 0 = 1 ∧ lengthPoly U 0 = Polynomial.X ∧
    lengthPoly W 0 = Polynomial.X ∧
    lengthPoly W 1 = Polynomial.X^2 + Polynomial.C (4*Polynomial.X : R) * Polynomial.X^3 ∧
    lengthPoly U 1 = Polynomial.C (2*Polynomial.X : R) * Polynomial.X^3 ∧
    lengthPoly V 1 = Polynomial.C (2*Polynomial.X : R) * Polynomial.X^2 := by
  have hN : IsBlock N := .inl rfl
  have hU : IsBlock U := .inr (.inl rfl)
  have hV : IsBlock V := .inr (.inr (.inl rfl))
  have hW : IsBlock W := .inr (.inr (.inr rfl))
  exact ⟨Polynomial.ext (fun n => (length_coeff hN 0 n).trans (zero_coeff n).1),
    Polynomial.ext (fun n => (length_coeff hV 0 n).trans (zero_coeff n).2.2.1),
    Polynomial.ext (fun n => (length_coeff hU 0 n).trans (zero_coeff n).2.1),
    Polynomial.ext (fun n => (length_coeff hW 0 n).trans (zero_coeff n).2.2.2),
    Polynomial.ext (fun n => (length_coeff hW 1 n).trans (unit_coeff n).1),
    Polynomial.ext (fun n => (length_coeff hU 1 n).trans (unit_coeff n).2.1),
    Polynomial.ext (fun n => (length_coeff hV 1 n).trans (unit_coeff n).2.2)⟩

def atIdentity : Series →+* PowerSeries (Polynomial ℤ) :=
  PowerSeries.map (Polynomial.mapRingHom (Polynomial.evalRingHom (0 : ℤ)))

theorem identity_series :
    atIdentity N = 1 ∧ atIdentity U = PowerSeries.X ∧ atIdentity V = 1 := by
  have h (f : Series) (n k : ℕ) :
      (PowerSeries.coeff n (atIdentity f)).coeff k = idSlice f k n := by
    rw [atIdentity,PowerSeries.coeff_map]
    change ((PowerSeries.coeff n f).map _).coeff k = _
    rw [Polynomial.coeff_map]; rfl
  refine ⟨?_,?_,?_⟩ <;> apply PowerSeries.ext <;> intro n <;> apply Polynomial.ext <;> intro k
  · rw [h,(identity_terms k n).1,PowerSeries.coeff_one]
    split_ifs <;> simp_all [Polynomial.coeff_one]
  · rw [h,(identity_terms k n).2.1,PowerSeries.coeff_X]
    split_ifs <;> simp_all [Polynomial.coeff_one]
  · rw [h,(identity_terms k n).2.2.1,PowerSeries.coeff_one]
    split_ifs <;> simp_all [Polynomial.coeff_one]

/-- One named projection per family of results for assembly. In a slice the
energy index precedes the length index. -/
structure Core : Prop where
  active (n : ℕ) : Nonempty (Quotient (interchange n) ≃ Orbit n)
  tally {n : ℕ} (y : DotOrbit n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    tops y.slot (i+1) (y.b j) - (if y.b j ∈ y.B i then 1 else 0) =
      if y.b j ∈ y.decode.A i then 1 else 0
  transition {n : ℕ} (x : Orbit n) (i : ℕ) :
    x.A (i+1) = (x.A i).erase (x.b i) ∪ x.pair i ∧ (x.pair i).card = 2 ∧
      Disjoint (x.pair i) ((x.A i).erase (x.b i))
  clean {n : ℕ} (x : Orbit n) (i : ℕ) : x.Clean i ↔ x.e i = 0 ∧ x.Closed i
  defect {n : ℕ} (x : Orbit n) : x.D ≤ x.K ∧ x.gaps ≤ x.D ∧ x.bad ≤ 2*x.K
  degreePolys (k : ℕ) :
    (lengthPoly N k).natDegree ≤ 2*k ∧ (lengthPoly V k).natDegree ≤ 2*k ∧
    (lengthPoly U k).natDegree ≤ 2*k+1 ∧ (lengthPoly W k).natDegree ≤ 2*k+1 ∧
    ((lengthPoly W k).map (Polynomial.evalRingHom (0 : ℤ))).natDegree ≤ k+1
  blockPolys :
    lengthPoly N 0 = 1 ∧ lengthPoly V 0 = 1 ∧ lengthPoly U 0 = Polynomial.X ∧
    lengthPoly W 0 = Polynomial.X ∧
    lengthPoly W 1 = Polynomial.X^2 + Polynomial.C (4*Polynomial.X : R) * Polynomial.X^3 ∧
    lengthPoly U 1 = Polynomial.C (2*Polynomial.X : R) * Polynomial.X^3 ∧
    lengthPoly V 1 = Polynomial.C (2*Polynomial.X : R) * Polynomial.X^2
  specialization :
    atIdentity N = 1 ∧ atIdentity U = PowerSeries.X ∧ atIdentity V = 1
  paired {n : ℕ} (x : Orbit n) : x.bad = 2*x.K ↔ Paired x
  uniqueZero {n : ℕ} (x : Orbit n) : x.K = 0 ↔ x = std n
  equality {n : ℕ} (x : Orbit n) (h : x.bad = 2*x.K) {i : ℕ} (hi : i < n) :
    x.Clean i ∨ (¬x.Closed i ∧ i+1 < n ∧ x.b i = i+1 ∧ x.b (i+1) = i ∧
      x.e i = 0 ∧ x.e (i+1) = 1) ∨
      (0 < i ∧ ¬x.Closed (i-1) ∧ x.b (i-1) = i ∧ x.b i = i-1 ∧
        x.e (i-1) = 0 ∧ x.e i = 1)
  sizes {n : ℕ} (x : Orbit n) (hm : middle x) (hk : x.K = 1) : n = 3 ∨ n = 4
  glue (d m : ℕ) (p : pieces d m) :
    let x := (gluingEquiv d m p).val
    x.K = p.1.val.K + p.2.val.K ∧ x.inv = p.1.val.inv + p.2.val.inv ∧
    (∀ i ≤ d, x.Clean i ↔ p.1.val.Clean i) ∧
    (∀ j ≤ m, x.Clean (d+j) ↔ p.2.val.Clean j)
  ordered (n : ℕ) :
    (∑ t : Triangle n, weight t.1.decode) = 2^(n-1) * P n
  small :
    P 0 = 1 ∧ unmarked 1 = 1 ∧ unmarked 2 = 1 + Polynomial.X ∧
      unmarked 3 = 1 + 5*Polynomial.X + 5*Polynomial.X^2 + Polynomial.X^3
  color (n k : ℕ) (hk : k ≤ n.choose 2) :
    Polynomial.eval 1 (a n k) = Polynomial.eval 1 (a n (n.choose 2-k))
  constant (n : ℕ) : (P n).coeff 0 = 1
  renewal : IsUnit (1-W) ∧ (F-N)*(1-W) = U*V
  fraction : F = N + U*V*Ring.inverse (1-W)
  degrees (k n : ℕ) :
    (2*k < n → slice N k n = 0 ∧ slice V k n = 0) ∧
    (2*k+1 < n → slice U k n = 0 ∧ slice W k n = 0)
  zero (n : ℕ) :
    slice N 0 n = (1 : Q).coeff n ∧ slice U 0 n = (Polynomial.X : Q).coeff n ∧
    slice V 0 n = (1 : Q).coeff n ∧ slice W 0 n = (Polynomial.X : Q).coeff n
  reverse : U = PowerSeries.X * V
  unit (n : ℕ) :
    slice W 1 n = (Polynomial.X^2 + Polynomial.C (4*Polynomial.X : R) * Polynomial.X^3).coeff n ∧
    slice U 1 n = (Polynomial.C (2*Polynomial.X : R) * Polynomial.X^3).coeff n ∧
    slice V 1 n = (Polynomial.C (2*Polynomial.X : R) * Polynomial.X^2).coeff n
  five :
    (univ.filter fun x : Orbit 3 => middle x ∧ x.K = 1).card = 1 ∧
    (univ.filter fun x : Orbit 4 => middle x ∧ x.K = 1).card = 4
  top (k : ℕ) (hk : 1 ≤ k) :
    slice N k (2*k) = (7:R)^(k-1) * Polynomial.X^k ∧
    slice U k (2*k+1) = 2 * (7:R)^(k-1) * Polynomial.X^k ∧
    slice V k (2*k) = 2 * (7:R)^(k-1) * Polynomial.X^k ∧
    slice W k (2*k+1) = 4 * (7:R)^(k-1) * Polynomial.X^k
  identity (k n : ℕ) :
    idSlice N k n = (if k = 0 ∧ n = 0 then 1 else 0) ∧
    idSlice U k n = (if k = 0 ∧ n = 1 then 1 else 0) ∧
    idSlice V k n = (if k = 0 ∧ n = 0 then 1 else 0) ∧
    (k+1 < n → idSlice W k n = 0)
  identityTop (k : ℕ) (hk : 1 ≤ k) : idSlice W k (k+1) = 4^(k-1)

theorem tc_a1_main : Core where
  active n := ⟨orbitEquiv n⟩
  tally := DotOrbit.running
  transition := Orbit.transition
  clean := Orbit.clean_iff
  defect := Orbit.defect_bound
  degreePolys := polynomial_degrees
  blockPolys := block_polynomials
  specialization := identity_series
  paired := equality_iff
  uniqueZero := Orbit.K_zero
  equality := Orbit.equality
  sizes := unit_sizes
  glue := gluing
  ordered := ordered_polynomial
  small := small_polynomials
  color := color_symmetry
  constant := P_constant
  renewal := renewal
  fraction := renewal_fraction
  degrees := degrees
  zero := zero_coeff
  reverse := reverse
  unit := unit_coeff
  five := unit_cardinalities
  top := top_blocks
  identity := identity_terms
  identityTop := identity_top

end Proofs.TriangleCoefficientStability.TC_A1
