import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

open Finset Filter

namespace Obstruction
noncomputable section

def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (1 : ℝ) / p

def hits (s : Finset ℕ) (u : ℕ) : ℕ := (s.filter (· ∣ u)).card

def few (s : Finset ℕ) (x n b : ℕ) : Finset ℕ :=
  (Ioc x (x+n)).filter (fun u => hits s u ≤ b)

def hit (p u : ℕ) : ℝ := if p ∣ u then 1 else 0

lemma hits_cast (s : Finset ℕ) (u : ℕ) :
    (hits s u : ℝ) = ∑ p ∈ s, hit p u := by
  simp [hit, hits, sum_boole]

lemma count_multiples (x n p : ℕ) (hp : 0 < p) :
    ((Ioc x (x+n)).filter (p ∣ ·)).card = (x+n)/p - x/p := by
  rw [← Nat.card_Ioc]
  symm
  apply card_bij (fun a _ => a*p)
  · intro a ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mp hl,
      (Nat.le_div_iff_mul_le hp).mp hu⟩, dvd_mul_left _ _⟩
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_right hp he
  · intro u hu
    obtain ⟨hm,hd⟩ := mem_filter.mp hu
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hm
    refine ⟨u / p, mem_Ioc.mpr ⟨?_, ?_⟩, Nat.div_mul_cancel hd⟩
    · rw [Nat.div_lt_iff_lt_mul hp, Nat.div_mul_cancel hd]
      exact hl
    · rw [Nat.le_div_iff_mul_le hp, Nat.div_mul_cancel hd]
      exact hh

lemma floor_err (x p : ℕ) (hp : 0 < p) :
    (x : ℝ) / p ≤ ((x / p : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by positivity : 0 < (p : ℝ))]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (x/p))).le

lemma count_err (x n p : ℕ) (hp : 0 < p) :
    (n : ℝ) * (1 / p : ℝ) - 1 ≤ ∑ u ∈ Ioc x (x+n), hit p u ∧
    ∑ u ∈ Ioc x (x+n), hit p u ≤ (n : ℝ) * (1 / p : ℝ) + 1 := by
  simp only [hit, sum_boole, count_multiples x n p hp,
    Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right x n)), mul_one_div]
  have h₁ := floor_err (x+n) p hp
  have h₂ := floor_err x p hp
  have h₃ := Nat.cast_div_le (α := ℝ) (m := x+n) (n := p)
  have h₄ := Nat.cast_div_le (α := ℝ) (m := x) (n := p)
  rw [Nat.cast_add, add_div] at h₁ h₃
  constructor <;> linarith

lemma joint (x n p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ∑ u ∈ Ioc x (x+n), hit p u * hit q u ≤
      (n : ℝ) * (1 / p : ℝ) * (1 / q : ℝ) + 1 +
      (if p = q then (n : ℝ) * (1 / p : ℝ) else 0) := by
  by_cases he : p = q
  · subst q
    simp only [↓reduceIte]
    have h : ∀ u, hit p u * hit p u = hit p u := by
      intro u
      simp [hit]
    simp_rw [h]
    linarith [(count_err x n p hp.pos).2,
      show 0 ≤ (n : ℝ) * (1 / p : ℝ) * (1 / p : ℝ) by positivity]
  simp only [he, ↓reduceIte, add_zero]
  have h : ∀ u, hit p u * hit q u = hit (p*q) u := by
    intro u
    have hl : p*q ∣ u ↔ p ∣ u ∧ q ∣ u :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
       fun h => ((Nat.coprime_primes hp hq).mpr he).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [hit, hl]
    split_ifs <;> simp_all
  simp_rw [h]
  refine (count_err x n (p*q) (Nat.mul_pos hp.pos hq.pos)).2.trans ?_
  simp only [Nat.cast_mul, mul_one_div, div_div, le_refl]

lemma moment_one (x n : ℕ) {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    n * mass s - s.card ≤ ∑ u ∈ Ioc x (x+n), (hits s u : ℝ) := by
  simp_rw [hits_cast]
  rw [sum_comm]
  simpa only [mass, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    using sum_le_sum (s := s) (fun p hp => (count_err x n p (hs p hp).pos).1)

lemma moment_two (x n : ℕ) {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ u ∈ Ioc x (x+n), (hits s u : ℝ)^2 ≤
      n * mass s ^ 2 + (s.card : ℝ)^2 + n * mass s := by
  let I := Ioc x (x+n)
  calc
    _ = ∑ p ∈ s, ∑ q ∈ s, ∑ u ∈ I, hit p u * hit q u := by
      simp only [hits_cast, pow_two, sum_mul, mul_sum, I]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ p ∈ s, ∑ q ∈ s, ((n : ℝ) * (1 / p : ℝ) * (1 / q : ℝ) + 1 +
            (if p = q then (n : ℝ) * (1 / p : ℝ) else 0)) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => joint x n p q (hs p hp) (hs q hq)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, ← sum_mul,
        sum_ite_eq, mass]
      simp [← mul_sum]
      ring

lemma variance (x n : ℕ) {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ u ∈ Ioc x (x+n), ((hits s u : ℝ) - mass s)^2 ≤
      n * mass s + (s.card : ℝ)^2 + 2 * mass s * s.card := by
  have hn : 0 ≤ mass s := sum_nonneg fun _ _ => by positivity
  have hl := mul_le_mul_of_nonneg_left (moment_one x n hs) (show 0 ≤ 2 * mass s by positivity)
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.add_sub_cancel_left]
  linarith [moment_two x n hs]

theorem lower_tail (x n b : ℕ) {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (hb : b ≤ mass s) :
    (few s x n b).card * (mass s - b)^2 ≤
      n * mass s + (s.card : ℝ)^2 + 2 * mass s * s.card := by
  refine le_trans ?_ (variance x n hs)
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show few s x n b ⊆ Ioc x (x+n) from filter_subset _ _)
    (fun u _ _ => sq_nonneg ((hits s u : ℝ) - mass s)))
  apply sum_le_sum
  intro u hu
  have hu' : (hits s u : ℝ) ≤ b := by exact_mod_cast (mem_filter.mp hu).2
  rw [← neg_sq ((hits s u : ℝ) - mass s), neg_sub]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hb) (sub_le_sub_left hu' _) _

lemma large_mass (C : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ C < mass s := by
  by_contra! h
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c := C) (fun n => Set.indicator_nonneg
      (fun p _ => by positivity) n) ?_
  intro u
  simpa only [mass, sum_filter, Set.indicator, Set.mem_ofPred_eq]
    using h (u.filter Nat.Prime) (fun _ hp => (mem_filter.mp hp).2)

lemma uniform_few (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℕ,
      ((few s x n b).card : ℝ) ≤ ε * n := by
  obtain ⟨s,hs,h⟩ := large_mass (max (2*b : ℝ) (8/ε))
  obtain ⟨hb,he⟩ := max_lt_iff.mp h
  have hm : 0 < mass s := lt_trans (by positivity) he
  obtain ⟨N,hN⟩ := exists_nat_gt (((s.card : ℝ)^2 + 2 * mass s * s.card) / mass s)
  refine ⟨s,hs,N,?_⟩
  intro n hn x
  have ha : (s.card : ℝ)^2 + 2 * mass s * s.card ≤ n * mass s :=
    (div_le_iff₀ hm).mp (hN.le.trans (by exact_mod_cast hn))
  have h1 : (mass s / 2)^2 ≤ (mass s - b)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : 2 * mass s ≤ ε * (mass s / 2)^2 := by
    have := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp he).le hm.le
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < (mass s / 2)^2 by positivity)
  calc
    _ ≤ (few s x n b).card * (mass s - b)^2 := by gcongr
    _ ≤ _ := lower_tail x n b hs (by linarith)
    _ ≤ (n : ℝ) * (2 * mass s) := by linarith
    _ ≤ (n : ℝ) * (ε * (mass s / 2)^2) := by gcongr
    _ = _ := by ring

end
end Obstruction

namespace Erdos235

def coprimeList (n : ℕ) : List ℕ :=
  ({a ∈ Finset.range n | n.Coprime a}).sort (· ≤ ·)

def gaps (n : ℕ) : List ℕ :=
  (coprimeList n).zipWith (fun a b ↦ b - a) (coprimeList n).tail

end Erdos235

namespace Erdos854

noncomputable def kthPrimorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

def gapSet (m : ℕ) : Finset ℕ :=
  (Erdos235.gaps m).toFinset

def maxGap (m : ℕ) : ℕ :=
  (gapSet m).sup id

end Erdos854

namespace Obstruction
open Erdos854

lemma primorial_pos (k : ℕ) : 0 < kthPrimorial k :=
  prod_pos fun i _ => (Nat.prime_nth_prime i).pos

lemma prime_divides {p k : ℕ} (hp : Nat.Prime p) (h : p < k) : p ∣ kthPrimorial k := by
  have hm : Nat.count Nat.Prime p ∈ range k :=
    mem_range.mpr (lt_of_le_of_lt (Nat.count_le _) h)
  have hx := dvd_prod_of_mem (Nat.nth Nat.Prime) hm
  rw [Nat.nth_count hp] at hx
  exact hx

theorem bounded_hits (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n ≥ K, ∀ x : ℕ,
      ((few (kthPrimorial k).primeFactors x n b).card : ℝ) ≤ ε * n := by
  obtain ⟨s,hs,N,hN⟩ := uniform_few b hε
  refine ⟨max N (s.sup id + 1), ?_⟩
  intro k hk n hn x
  refine le_trans ?_ (hN n ((le_max_left _ _).trans hn) x)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨hu,hb⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨hu, le_trans ?_ hb⟩
  apply card_le_card
  apply filter_subset_filter
  intro p hp
  have hpk : p < k := lt_of_le_of_lt (le_sup (f := id) hp)
    ((le_max_right _ _).trans hk)
  exact Nat.mem_primeFactors.mpr ⟨hs p hp, prime_divides (hs p hp) hpk, (primorial_pos k).ne'⟩

lemma lower_first_gap {m k : ℕ} (hm : 3 ≤ m)
    (h : ∀ a : ℕ, 1 < a → m.Coprime a → k ≤ a) : k - 1 ≤ maxGap m := by
  let l := Erdos235.coprimeList m
  have mem : ∀ u, u ∈ l ↔ u < m ∧ m.Coprime u := by
    intro u
    simp [l, Erdos235.coprimeList]
  have sorted : l.Pairwise (· < ·) := (sortedLT_sort _).pairwise
  have ho : 1 ∈ l := (mem 1).mpr ⟨by omega, Nat.coprime_one_right m⟩
  have he : m-1 ∈ l := (mem _).mpr ⟨by omega,
    (Nat.coprime_self_sub_right (by omega : 1 ≤ m)).mpr (Nat.coprime_one_right m)⟩
  have hz : 0 ∉ l := by simp [mem]; omega
  match hl : l with
  | [] => simp at ho
  | [a] => simp at ho he; omega
  | a :: b :: t =>
    rw [List.pairwise_cons] at sorted
    have ha : a = 1 := by
      rcases List.mem_cons.mp ho with heq | hm'
      · exact heq.symm
      have := sorted.1 _ hm'
      have hne : a ≠ 0 := by intro h0; exact hz (List.mem_cons.mpr (.inl h0.symm))
      omega
    have hb : a < b := sorted.1 b (by simp)
    have hbm : m.Coprime b := ((mem b).mp (by simp)).2
    have hk := h b (by omega) hbm
    have hg : b-a ∈ gapSet m := by
      change b-a ∈ (l.zipWith (fun a b => b - a) l.tail).toFinset
      simp [hl]
    exact le_trans (show k-1 ≤ b-a by omega) (le_sup (f := id) hg)

lemma maxGap_lower (k : ℕ) (hk : 4 ≤ k) : k-1 ≤ maxGap (kthPrimorial k) := by
  have hm := Nat.le_of_dvd (primorial_pos k) (prime_divides Nat.prime_three (by omega : 3 < k))
  apply lower_first_gap hm
  intro a ha hc
  by_contra! h
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  have hpk := lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < a) hpa) h
  exact (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (prime_divides hp hpk))) hpa

theorem few_at_maximum (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℕ,
      ((few (kthPrimorial k).primeFactors x (maxGap (kthPrimorial k)) b).card : ℝ) ≤
        ε * maxGap (kthPrimorial k) := by
  obtain ⟨K,hK⟩ := bounded_hits b hε
  filter_upwards [eventually_ge_atTop (K + 4)] with k hk
  exact hK k (by omega) _ ((show K ≤ k-1 by omega).trans (maxGap_lower k (by omega)))

def changed (m x y : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => x % p ≠ y % p)

lemma hit_subset {m x y i : ℕ} (h : m.Coprime (y+i)) :
    m.primeFactors.filter (· ∣ x+i) ⊆ changed m x y := by
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp, ?_⟩
  intro he
  obtain ⟨hp',hpm,_⟩ := Nat.mem_primeFactors.mp hp
  have he' : x ≡ y [MOD p] := he
  exact hp'.coprime_iff_not_dvd.mp (h.of_dvd_left hpm)
    (((he'.add_right i).dvd_iff (dvd_refl _)).mp hd)

theorem anchored_obstruction (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (x : ℕ) (D : Finset ℕ),
      (∀ d ∈ D, 0 < d ∧ d ≤ maxGap (kthPrimorial k) ∧
        ∃ y : ℕ, (changed (kthPrimorial k) x y).card ≤ b ∧
          (kthPrimorial k).Coprime (y+d)) →
      (D.card : ℝ) ≤ ε * maxGap (kthPrimorial k) := by
  filter_upwards [few_at_maximum b hε] with k hk
  intro x D hD
  refine le_trans ?_ (hk x)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun d => x+d)
  · intro d hd
    obtain ⟨hl,hu,y,hy,hc⟩ := hD d hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.lt_add_of_pos_right hl, Nat.add_le_add_left hu _⟩,
      (card_le_card (hit_subset hc)).trans hy⟩
  · intro a _ b _ he
    exact Nat.add_left_cancel he

lemma common_exposure {m x y z i j : ℕ} (hm : m ≠ 0)
    (hy : (changed m x y).card ≤ 1) (hz : (changed m x z).card ≤ 1)
    (hi : ¬ m.Coprime (x+i)) (hj : ¬ m.Coprime (x+j))
    (hyi : m.Coprime (y+i)) (hzi : m.Coprime (z+i))
    (hyj : m.Coprime (y+j)) : m.Coprime (z+j) := by
  obtain ⟨p,hp,hpm,hpi⟩ := Nat.Prime.not_coprime_iff_dvd.mp hi
  obtain ⟨q,hq,hqm,hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hj
  have hp' : p ∈ m.primeFactors.filter (· ∣ x+i) := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hpm,hm⟩, hpi⟩
  have hq' : q ∈ m.primeFactors.filter (· ∣ x+j) := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq,hqm,hm⟩, hqj⟩
  have hpz := hit_subset hzi hp'
  have he := card_le_one_iff.mp hy (hit_subset hyi hp') (hit_subset hyj hq')
  subst q
  apply Nat.coprime_of_dvd
  intro r hr hrm hrj
  by_cases hpr : p = r
  · subst r
    exact (mem_filter.mp hpz).2 (Nat.ModEq.add_right_cancel' j
      ((Nat.modEq_zero_iff_dvd.mpr hqj).trans (Nat.modEq_zero_iff_dvd.mpr hrj).symm))
  have hr' : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,hrm,hm⟩
  have hzr : x ≡ z [MOD r] := by
    by_contra heq
    exact hpr (card_le_one_iff.mp hz hpz (mem_filter.mpr ⟨hr',heq⟩))
  have hxj := ((hzr.add_right j).dvd_iff (dvd_refl _)).mpr hrj
  exact hpr (card_le_one_iff.mp hy (hit_subset hyi hp')
    (hit_subset hyj (mem_filter.mpr ⟨hr',hxj⟩)))

def LocalGap (m x n d a y : ℕ) : Prop :=
  0 < d ∧ a + d ≤ n ∧ (changed m x y).card ≤ 1 ∧ m.Coprime (y+a) ∧
  m.Coprime (y+(a+d)) ∧ ∀ j, a < j → j < a+d → ¬ m.Coprime (y+j)

lemma shorter_impossible {m x n a d e y z : ℕ} (hm : m ≠ 0)
    (hc : ∀ i, 0 < i → i < n → ¬ m.Coprime (x+i))
    (ha : 0 < a) (hd : LocalGap m x n d a y) (he : LocalGap m x n e a z)
    (hde : d < e) : False := by
  obtain ⟨hd,_,hy,hyi,hyj,_⟩ := hd
  obtain ⟨_,hen,hz,hzi,_,hgap⟩ := he
  exact hgap (a+d) (by omega) (by omega) (common_exposure hm hy hz
    (hc a ha (by omega)) (hc (a+d) (by omega) (by omega)) hyi hzi hyj)

theorem one_edit_bound {m x n : ℕ} (hm : m ≠ 0)
    (hc : ∀ i, 0 < i → i < n → ¬ m.Coprime (x+i))
    (D : Finset ℕ) (hD : ∀ d ∈ D, ∃ a y, LocalGap m x n d a y) :
    D.card ≤ 2 * (few m.primeFactors x n 1).card := by
  classical
  choose! a y h using hD
  let key := fun d => (decide (a d = 0), x + if a d = 0 then d else a d)
  rw [← show (univ : Finset Bool).card = 2 by simp, ← card_product]
  apply card_le_card_of_injOn key
  · intro d hd
    refine mem_product.mpr ⟨mem_univ _, ?_⟩
    obtain ⟨hd',hn,hy,hi,hj,_⟩ := h d hd
    change x + (if a d = 0 then d else a d) ∈ few m.primeFactors x n 1
    split
    next ha =>
      rw [ha,zero_add] at hj
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
        (card_le_card (hit_subset hj)).trans hy⟩
    next ha =>
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
        (card_le_card (hit_subset hi)).trans hy⟩
  · intro d hd e he heq
    by_cases ha : a d = 0
    · by_cases hb : a e = 0 <;> simp [key,ha,hb] at heq
      exact heq
    by_cases hb : a e = 0
    · simp [key,ha,hb] at heq
    have hab : a d = a e := by simpa [key,ha,hb] using heq
    have hy := h d hd
    have hz := h e he
    rw [← hab] at hz
    rcases lt_trichotomy d e with hlt | h' | hgt
    · exact (shorter_impossible hm hc (by omega) hy hz hlt).elim
    · exact h'
    · exact (shorter_impossible hm hc (by omega) hz hy hgt).elim

theorem one_edit_obstruction {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (x : ℕ) (D : Finset ℕ),
      (∀ i, 0 < i → i < maxGap (kthPrimorial k) → ¬ (kthPrimorial k).Coprime (x+i)) →
      (∀ d ∈ D, ∃ a y, LocalGap (kthPrimorial k) x (maxGap (kthPrimorial k)) d a y) →
      (D.card : ℝ) ≤ ε * maxGap (kthPrimorial k) := by
  filter_upwards [few_at_maximum 1 (half_pos hε)] with k hk
  intro x D hc hD
  have ht := Nat.cast_le (α := ℝ) |>.mpr
    (one_edit_bound (primorial_pos k).ne' hc D hD)
  push_cast at ht
  linarith [hk x]

end Obstruction

namespace Obstruction
open Erdos854 Erdos235

lemma adjacent {u v : ℕ} (h : u < v) (l : List ℕ)
    (hs : l.Pairwise (· < ·)) (hu : u ∈ l) (hv : v ∈ l)
    (hn : ∀ w ∈ l, u < w → w < v → False) :
    v-u ∈ l.zipWith (fun a b => b - a) l.tail := by
  induction l with
  | nil => simp at hu
  | cons a t ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hs
    have hu' : a ≤ u := by
      rcases List.mem_cons.mp hu with rfl | hm
      · exact le_rfl
      · exact (hl u hm).le
    have hv' : v ∈ t := (List.mem_cons.mp hv).resolve_left (by omega)
    have hn' : ∀ w ∈ t, u < w → w < v → False :=
      fun w hw => hn w (List.mem_cons_of_mem _ hw)
    rcases List.mem_cons.mp hu with he | hm
    · subst a
      cases t with
      | nil => simp at hv'
      | cons b r =>
        rcases List.mem_cons.mp hv' with heq | hm'
        · subst b
          simp
        · exact (hn' b (by simp) (hl b (by simp)) ((List.pairwise_cons.mp ht).1 _ hm')).elim
    · have hmem := ih ht hm hv' hn'
      cases t with
      | nil => simp at hm
      | cons b r => exact List.mem_cons_of_mem _ hmem

lemma internal_gap {m u d : ℕ} (hm : 1 < m) (hd : 2 < d) (hu : u < m)
    (hc : m.Coprime u) (hv : m.Coprime (u+d))
    (hi : ∀ i, 0 < i → i < d → ¬ m.Coprime (u+i)) :
    d ∈ gapSet m := by
  have missing : ∀ w : ℕ, u < w → w < u+d → ¬ m.Coprime w := by
    intro w hl hh
    simpa [Nat.add_sub_of_le hl.le] using hi (w-u) (by omega) (by omega)
  have he : u+d < m := by
    by_contra! h
    rcases lt_or_ge u (m-1) with hlu | hlu
    · exact missing (m-1) hlu (by omega)
        ((Nat.coprime_self_sub_right (by omega : 1 ≤ m)).mpr (Nat.coprime_one_right m))
    · exact missing (m+1) (by omega) (by omega) (by simp)
  have mem : ∀ w, w ∈ coprimeList m ↔ w < m ∧ m.Coprime w := by
    intro w
    simp [coprimeList]
  have hg := adjacent (show u < u+d by omega) (coprimeList m)
    (sortedLT_sort _).pairwise ((mem u).mpr ⟨hu,hc⟩) ((mem _).mpr ⟨he,hv⟩)
    (fun w hw h₁ h₂ => missing w h₁ h₂ ((mem w).mp hw).2)
  rw [Nat.add_sub_cancel_left] at hg
  exact List.mem_toFinset.mpr hg

lemma safe_residue {p : ℕ} (hp : 2 < p) (d : ℕ) :
    ∃ r : ℕ, ¬ p ∣ r ∧ ¬ p ∣ r+d := by
  by_cases h : p ∣ 1+d
  · refine ⟨2, Nat.not_dvd_of_pos_of_lt (by decide) hp, ?_⟩
    intro h'
    have h1 : p ∣ 1 := by
      convert Nat.dvd_sub h' h using 1
      omega
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 1 < p) h1
  · exact ⟨1, Nat.not_dvd_of_pos_of_lt (by decide) (by omega), h⟩

def support (m u : ℕ) : Finset ℕ := m.primeFactors.filter (· ∣ u)

theorem drop_gap {m u d : ℕ} {S : Finset ℕ} (hm : 1 < m) (hd : 2 < d)
    (hS : ∀ p ∈ S, 2 < p)
    (hl : support m u ⊆ S) (hr : support m (u+d) ⊆ S)
    (hcov : ∀ i, 0 < i → i < d → ¬ support m (u+i) ⊆ S) :
    d ∈ gapSet m := by
  classical
  have h0 : m ≠ 0 := by omega
  have residues : ∀ p ∈ m.primeFactors, ∃ r : ℕ, ¬ p ∣ r ∧ ¬ p ∣ r+d ∧
      (p ∉ S → r = u) := by
    intro p hp
    by_cases h : p ∈ S
    · obtain ⟨r,h₁,h₂⟩ := safe_residue (hS p h) d
      exact ⟨r,h₁,h₂,fun h' => (h' h).elim⟩
    · exact ⟨u,fun h' => h (hl (mem_filter.mpr ⟨hp,h'⟩)),
        fun h' => h (hr (mem_filter.mpr ⟨hp,h'⟩)), fun _ => rfl⟩
  choose! r h using residues
  have hp : ∀ p ∈ m.primeFactors, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp hp).1
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset r id m.primeFactors
    (fun p h' => (hp p h').ne_zero)
    (fun p h₁ q h₂ hne => (Nat.coprime_primes (hp p h₁) (hp q h₂)).mpr hne)
  have eq : ∀ p ∈ m.primeFactors, z % m ≡ r p [MOD p] := by
    intro p h'
    exact ((Nat.mod_modEq z m).of_dvd (Nat.mem_primeFactors.mp h').2.1).trans (hz p h')
  apply internal_gap hm hd (Nat.mod_lt z (by omega : 0 < m))
  · apply Nat.coprime_of_dvd
    intro p h₁ h₂ hdv
    have hp' := Nat.mem_primeFactors.mpr ⟨h₁,h₂,h0⟩
    exact (h p hp').1 (((eq p hp').dvd_iff (dvd_refl _)).mp hdv)
  · apply Nat.coprime_of_dvd
    intro p h₁ h₂ hdv
    have hp' := Nat.mem_primeFactors.mpr ⟨h₁,h₂,h0⟩
    exact (h p hp').2.1 ((((eq p hp').add_right d).dvd_iff (dvd_refl _)).mp hdv)
  · intro i hi hid hc
    apply hcov i hi hid
    intro p h'
    obtain ⟨h',hdv⟩ := mem_filter.mp h'
    by_contra hns
    have he := eq p h'
    rw [(h p h').2.2 hns] at he
    exact (hp p h').coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.mem_primeFactors.mp h').2.1)
      (((he.add_right i).dvd_iff (dvd_refl _)).mpr hdv)

theorem endpoint_drop_iff (m u d : ℕ) :
    (∃ S : Finset ℕ, (∀ p ∈ S, 2 < p) ∧ support m u ⊆ S ∧ support m (u+d) ⊆ S ∧
      ∀ i, 0 < i → i < d → ¬ support m (u+i) ⊆ S) ↔
    (∀ p ∈ support m u ∪ support m (u+d), 2 < p) ∧
      ∀ i, 0 < i → i < d → ¬ support m (u+i) ⊆ support m u ∪ support m (u+d) := by
  constructor
  · rintro ⟨S,hS,hl,hr,hi⟩
    have hs := union_subset hl hr
    exact ⟨fun p hp => hS p (hs hp), fun i ha hb hc => hi i ha hb (hc.trans hs)⟩
  · rintro ⟨hS,hi⟩
    exact ⟨_,hS,subset_union_left,subset_union_right,hi⟩

end Obstruction

namespace Obstruction

/-- After dropping S the sites with support contained in S survive. -/
def DropPair (f : ℕ → Finset ℕ) (Q : Finset ℕ) (n d a : ℕ) : Prop :=
  0 < d ∧ a+d ≤ n ∧ ∃ S ⊆ Q, f a ⊆ S ∧ f (a+d) ⊆ S ∧
    ∀ j, a < j → j < a+d → ¬ f j ⊆ S

def labels (f : ℕ → Finset ℕ) (Q : Finset ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  ((range (n+1)).image f).filter (· ⊆ Q)

lemma bucket_sep {a b d e L : ℕ} (hL : 0 < L) (he : L ≤ e) (h : a+d ≤ b) :
    (a+d)/L < (b+e)/L := by
  apply Nat.lt_of_succ_le
  rw [Nat.le_div_iff_mul_le hL, Nat.succ_mul]
  exact Nat.add_le_add ((Nat.div_mul_le_self (a+d) L).trans h) he

lemma bucket_unique {f : ℕ → Finset ℕ} {Q : Finset ℕ} {n a b d e L : ℕ}
    (hL : 0 < L) (he : L ≤ e) (hp : DropPair f Q n d a)
    (hs : f a = f b) (hb : (a+d)/L = (b+e)/L) : b ≤ a := by
  obtain ⟨_,_,S,_,h₁,_,hi⟩ := hp
  by_contra! h
  have h' : b < a+d := by
    by_contra! h'
    exact (bucket_sep hL he h').ne hb
  exact hi b h h' (hs ▸ h₁)

theorem long_drop_bound {f : ℕ → Finset ℕ} {Q : Finset ℕ} {n L : ℕ}
    (hL : 0 < L) (D : Finset ℕ) (hD : ∀ d ∈ D, ∃ a, DropPair f Q n d a) :
    (D.filter (L ≤ ·)).card ≤ (labels f Q n).card ^ 2 * (n/L) := by
  classical
  choose! a ha using hD
  let C := labels f Q n
  let key := fun d => ((f (a d), f (a d + d)), (a d + d)/L)
  have hc' : ((C ×ˢ C) ×ˢ Ioc 0 (n/L)).card = C.card ^ 2 * (n/L) := by
    simp [card_product,pow_two]
  rw [← hc']
  apply card_le_card_of_injOn key
  · intro d hd
    obtain ⟨hd,hld⟩ := mem_filter.mp hd
    obtain ⟨_,hn,S,hS,h₁,h₂,_⟩ := ha d hd
    refine mem_product.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_filter.mpr ⟨mem_image_of_mem f (mem_range.mpr (by omega : a d < n+1)),
        h₁.trans hS⟩
    · exact mem_filter.mpr ⟨mem_image_of_mem f (mem_range.mpr (by omega : a d+d < n+1)),
        h₂.trans hS⟩
    · change (a d + d)/L ∈ Ioc 0 (n/L)
      exact mem_Ioc.mpr ⟨Nat.div_pos (by omega) hL, Nat.div_le_div_right hn⟩
  · intro d hd e he heq
    obtain ⟨hd,hld⟩ := mem_filter.mp hd
    obtain ⟨he,hle⟩ := mem_filter.mp he
    simp only [key, Prod.mk.injEq] at heq
    obtain ⟨⟨hs,ht⟩,hb⟩ := heq
    have hab := le_antisymm (bucket_unique hL hld (ha e he) hs.symm hb.symm)
      (bucket_unique hL hle (ha d hd) hs hb)
    obtain ⟨hpos,_,S,_,_,hend,hi⟩ := ha d hd
    obtain ⟨hpos',_,T,_,_,hend',hi'⟩ := ha e he
    rcases lt_trichotomy d e with h | h | h
    · exact (hi' (a d+d) (by omega) (by omega) (ht.symm ▸ hend')).elim
    · exact h
    · exact (hi (a e+e) (by omega) (by omega) (ht ▸ hend)).elim

theorem subset_drop_bound {f : ℕ → Finset ℕ} {Q : Finset ℕ} {n : ℕ}
    (D : Finset ℕ) (hD : ∀ d ∈ D, ∃ a, DropPair f Q n d a) :
    D.card ≤ 2 * (labels f Q n).card * (n.sqrt + 1) := by
  let c := (labels f Q n).card
  let t := n.sqrt + 1
  by_cases hd : D.Nonempty
  · have hc : 0 < c := by
      obtain ⟨d,h⟩ := hd
      obtain ⟨a,_,hn,S,hS,h₁,_⟩ := hD d h
      exact card_pos.mpr ⟨f a, mem_filter.mpr
        ⟨mem_image_of_mem f (mem_range.mpr (by omega : a < n+1)),h₁.trans hS⟩⟩
    have ht : 0 < t := Nat.succ_pos _
    have hl := long_drop_bound (Nat.mul_pos hc ht) D hD
    have hshort : (D.filter (fun d => ¬ c*t ≤ d)).card ≤ c*t := by
      exact (card_le_card (show D.filter (fun d => ¬ c*t ≤ d) ⊆ range (c*t)
        from fun d h => mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2))).trans (card_range _).le
    have hdiv : c * (n / (c*t)) ≤ t := by
      apply le_of_mul_le_mul_right _ ht
      rw [mul_right_comm, mul_comm (c*t)]
      exact (Nat.div_mul_le_self n (c*t)).trans (by
        simpa [t,pow_two] using (Nat.lt_succ_sqrt n).le)
    have hlong : (D.filter (c*t ≤ ·)).card ≤ c*t :=
      hl.trans (by
        change c^2 * (n/(c*t)) ≤ c*t
        rw [sq,mul_assoc]
        exact Nat.mul_le_mul_left c hdiv)
    have hadd := card_filter_add_card_filter_not (s := D) (c*t ≤ ·)
    change D.card ≤ 2*c*t
    rw [mul_assoc, two_mul]
    exact hadd ▸ Nat.add_le_add hlong hshort
  · simp [not_nonempty_iff_eq_empty.mp hd]

end Obstruction

namespace Obstruction
open Erdos854 Erdos235

theorem drop_pair_mem {m x n d a : ℕ} (hm : 1 < m) (hd : 2 < d)
    {Q : Finset ℕ} (hq : ∀ p ∈ Q, 2 < p)
    (h : DropPair (fun i => support m (x+i)) Q n d a) : d ∈ gapSet m := by
  obtain ⟨_,_,S,hs,hl,hr,hi⟩ := h
  simp only [← Nat.add_assoc] at hr
  refine drop_gap hm hd (fun p hp => hq p (hs hp)) hl hr ?_
  intro i hi₀ hid
  simpa only [Nat.add_assoc] using hi (a+i) (by omega) (by omega)

theorem sparse_support_barrier {f : ℕ → Finset ℕ} {Q : Finset ℕ} {n : ℕ}
    (D : Finset ℕ) (hD : ∀ d ∈ D, ∃ a, DropPair f Q n d a) :
    D.card ≤ 2 * (Q.card + 1 + ((labels f Q n).filter (fun t => 2 ≤ t.card)).card)
      * (n.sqrt + 1) := by
  let C := labels f Q n
  let U := insert (∅ : Finset ℕ) (Q.image (fun p => ({p} : Finset ℕ)))
  have hu : U.card ≤ Q.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have hc : C ⊆ U ∪ C.filter (fun t => 2 ≤ t.card) := by
    intro t ht
    have htq := (mem_filter.mp ht).2
    by_cases h : 2 ≤ t.card
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,h⟩)
    apply mem_union_left
    by_cases he : t.card = 0
    · rw [card_eq_zero.mp he]
      exact mem_insert_self _ _
    obtain ⟨p,hp⟩ := card_eq_one.mp (show t.card = 1 by omega)
    rw [hp] at htq ⊢
    exact mem_insert_of_mem (mem_image_of_mem _ (htq (mem_singleton_self p)))
  have hcount := (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add_right hu _))
  exact (subset_drop_bound D hD).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcount))

theorem drop_card_transfer {m x n : ℕ} (hm : 1 < m) {Q : Finset ℕ}
    (hq : ∀ p ∈ Q, 2 < p) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 2 < d ∧ ∃ a, DropPair (fun i => support m (x+i)) Q n d a) :
    D.card ≤ (gapSet m).card := by
  apply card_le_card
  intro d hd
  obtain ⟨h,a,ha⟩ := hD d hd
  exact drop_pair_mem hm h hq ha

theorem subgap_spacing {m a b : ℕ} (hb : b < m) (hab : a < b)
    (ha : m.Coprime a) (hc : m.Coprime b)
    (hi : ∀ w, a < w → w < b → ¬ m.Coprime w) : b-a ≤ maxGap m := by
  have mem : ∀ w, w ∈ coprimeList m ↔ w < m ∧ m.Coprime w := by
    intro w
    simp [coprimeList]
  have hg := adjacent hab (coprimeList m)
    (sortedLT_sort _).pairwise ((mem a).mpr ⟨hab.trans hb,ha⟩) ((mem _).mpr ⟨hb,hc⟩)
    (fun w hw h₁ h₂ => hi w h₁ h₂ ((mem w).mp hw).2)
  exact le_sup (f := id) (show b-a ∈ gapSet m from List.mem_toFinset.mpr hg)

lemma coprime_modEq {m a b : ℕ} (he : a ≡ b [MOD m]) :
    m.Coprime a ↔ m.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm m a,
    Nat.gcd_comm m b, he.gcd_eq]

theorem subgap_spacing_periodic {m a b : ℕ} (hm : 1 < m) (hab : a < b)
    (ha : m.Coprime a) (hc : m.Coprime b)
    (hi : ∀ w, a < w → w < b → ¬ m.Coprime w) : b-a ≤ max 2 (maxGap m) := by
  by_cases hd : 2 < b-a
  · have h : b-a ∈ gapSet m := by
      refine internal_gap hm hd (Nat.mod_lt a (by omega : 0 < m))
        ((coprime_modEq (Nat.mod_modEq a m)).mpr ha) ?_ ?_
      · apply (coprime_modEq ((Nat.mod_modEq a m).add_right (b-a))).mpr
        rwa [Nat.add_sub_of_le hab.le]
      · intro i hl hu he
        exact hi (a+i) (by omega) (by omega)
          ((coprime_modEq ((Nat.mod_modEq a m).add_right i)).mp he)
    exact le_trans (le_sup (f := id) h) (le_max_right _ _)
  · exact le_trans (le_of_not_gt hd) (le_max_left _ _)

end Obstruction

namespace Obstruction.Ramp

/-- All lengths in this local model are in half units. -/
def height (s t i : ℕ) := s*t^4 + min i (t^2) * s*t^3

def lengths (s t i : ℕ) : Finset ℕ :=
  Icc 1 (height s t (i - t^3)) ∪ (range (i+1)).image (height s t)

lemma mono_height (s t : ℕ) : Monotone (height s t) := by
  intro i j h
  unfold height
  gcongr

theorem nested (s t : ℕ) : Monotone (lengths s t) := by
  intro i j hij
  exact union_subset_union (Icc_subset_Icc le_rfl (mono_height s t (Nat.sub_le_sub_right hij _)))
    (image_subset_image (range_mono (Nat.add_le_add_right hij 1)))

theorem maximum (s t i : ℕ) : (lengths s t i).sup id = height s t i := by
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (mem_Icc.mp h).2.trans (mono_height s t (Nat.sub_le _ _))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mono_height s t (Nat.le_of_lt_succ (mem_range.mp hj))
  · exact le_sup (f := id) (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega))))

theorem lag_transfer {i j : ℕ} (s t : ℕ) (h : i+t^3 ≤ j) :
    Icc 1 (height s t i) ⊆ lengths s t j :=
  Subset.trans (Icc_subset_Icc le_rfl (mono_height s t (show i ≤ j-t^3 by omega)))
    subset_union_left

theorem slow_step (s t i : ℕ) :
    t * height s t (i+1) ≤ (t+1) * height s t i := by
  unfold height
  have hm : min (i+1) (t^2) ≤ min i (t^2) + 1 := by omega
  calc
    _ ≤ t * (s*t^4 + (min i (t^2)+1)*s*t^3) := by gcongr
    _ ≤ _ := by
      have hh := Nat.zero_le (min i (t^2)*s*t^3)
      linarith

theorem tip_bound {s t : ℕ} (hs : 0 < s) (ht : 2 ≤ t) :
    (t+1) * (lengths s t (t^2)).card ≤ 2 * height s t (t^2) := by
  have h2 : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : t^2+1 ≤ s*t^4 := by
    have hx : 2 ≤ t^2 := by nlinarith
    have ha := Nat.mul_le_mul_right (t^4) (show 1 ≤ s by omega)
    nlinarith [show t^4 = (t^2)^2 by ring]
  have hcard : (lengths s t (t^2)).card ≤ s*t^4 + (t^2+1) := by
    unfold lengths
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · simp [Nat.sub_eq_zero_of_le h2, height, Nat.card_Icc]
    · exact card_image_le.trans (card_range _).le
  calc
    _ ≤ (t+1) * (s*t^4 + s*t^4) := Nat.mul_le_mul_left _
      (hcard.trans (Nat.add_le_add_left h3 _))
    _ = _ := by simp only [height,min_self]; ring

theorem no_uniform_fraction {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∃ t ≥ K, ∀ s : ℕ, 0 < s →
      ((lengths s t (t^2)).card : ℝ) < c * height s t (t^2) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2/c)
  let t := a + K + 2
  have ht : 2 ≤ t := by unfold t; omega
  refine ⟨t,by unfold t; omega,?_⟩
  intro s hs
  have hm : 0 < height s t (t^2) := by unfold height; positivity
  have he : (2 : ℝ) < ((t : ℝ)+1)*c := (div_lt_iff₀ hc).mp (ha.trans
    (by exact_mod_cast (show a < t+1 by unfold t; omega)))
  have hb : ((t : ℝ)+1) * (lengths s t (t^2)).card ≤ 2 * (height s t (t^2) : ℝ) :=
    by exact_mod_cast tip_bound hs ht
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ t+1 by positivity)
  rw [← mul_assoc]
  exact hb.trans_lt (mul_lt_mul_of_pos_right he (by exact_mod_cast hm))

end Obstruction.Ramp

namespace Obstruction
open Erdos854

theorem lower_survivor {l m u : ℕ} (hm : m ≠ 0) (hl : l ∣ m) :
    support m u ⊆ m.primeFactors \ l.primeFactors ↔ l.Coprime u := by
  constructor
  · intro hs
    apply Nat.coprime_of_dvd
    intro p hp hpl hpu
    have hpm := hpl.trans hl
    have h₁ := Nat.mem_primeFactors.mpr ⟨hp,hpm,hm⟩
    have h₂ := Nat.mem_primeFactors.mpr ⟨hp,hpl,ne_zero_of_dvd_ne_zero hm hl⟩
    exact (mem_sdiff.mp (hs (mem_filter.mpr ⟨h₁,hpu⟩))).2 h₂
  · intro hc p hp
    obtain ⟨hp,hpu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨hp,?_⟩
    intro hpl
    obtain ⟨hp',hpl,_⟩ := Nat.mem_primeFactors.mp hpl
    exact hp'.coprime_iff_not_dvd.mp (hc.of_dvd_left hpl) hpu

lemma primorial_dvd {j k : ℕ} (hj : j ≤ k) : kthPrimorial j ∣ kthPrimorial k :=
  prod_dvd_prod_of_subset _ _ (Nat.nth Nat.Prime) (range_mono hj)

theorem jump_spacing {j k x a b : ℕ} (hj : j ≤ k) (hm : 1 < kthPrimorial j) (hab : a < b)
    (ha : support (kthPrimorial k) (x+a) ⊆
      (kthPrimorial k).primeFactors \ (kthPrimorial j).primeFactors)
    (hb : support (kthPrimorial k) (x+b) ⊆
      (kthPrimorial k).primeFactors \ (kthPrimorial j).primeFactors)
    (hi : ∀ i, a < i → i < b → ¬ support (kthPrimorial k) (x+i) ⊆
      (kthPrimorial k).primeFactors \ (kthPrimorial j).primeFactors) :
    b-a ≤ max 2 (maxGap (kthPrimorial j)) := by
  have he := fun u => lower_survivor (u := u) (primorial_pos k).ne' (primorial_dvd hj)
  have hc : ∀ w, x+a < w → w < x+b → ¬ (kthPrimorial j).Coprime w := by
    intro w hl hu hw
    apply hi (w-x) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : x ≤ w)]
    exact (he _).mpr hw
  simpa only [Nat.add_sub_add_left] using subgap_spacing_periodic hm
    (show x+a < x+b by omega) ((he _).mp ha) ((he _).mp hb) hc

lemma units_six : Erdos235.coprimeList 6 = [1,5] := by
  apply List.SortedLT.eq_of_mem_iff (sortedLT_sort _) (by simp [List.sortedLT_cons]; exact List.sortedLT_nil)
  intro a
  simp only [mem_sort,mem_filter,mem_range]
  by_cases h : a < 6
  · interval_cases a <;> decide
  · simp [h]; omega

lemma units_thirty : Erdos235.coprimeList 30 = [1,7,11,13,17,19,23,29] := by
  apply List.SortedLT.eq_of_mem_iff (sortedLT_sort _) (by simp [List.sortedLT_cons]; exact List.sortedLT_nil)
  intro a
  simp only [mem_sort,mem_filter,mem_range]
  by_cases h : a < 30
  · interval_cases a <;> decide
  · simp [h]; omega

example : gapSet 6 = {4} := by
  unfold gapSet Erdos235.gaps
  rw [units_six]
  decide

lemma gaps_thirty : gapSet 30 = {2,4,6} := by
  unfold gapSet Erdos235.gaps
  rw [units_thirty]
  decide

example : maxGap 30 = 6 := by
  rw [maxGap,gaps_thirty]
  decide
example : support 30 15 = {3,5} := by decide +kernel

end Obstruction

namespace Obstruction
open Erdos854

theorem unit_in_window {m : ℕ} (hm : 1 < m) (x : ℕ) :
    ∃ i < max 2 (maxGap m), m.Coprime (x+i) := by
  let t := x+m
  let A := (range t).filter (m.Coprime ·)
  let B := (Icc t (t*m+1)).filter (m.Coprime ·)
  have ha : A.Nonempty :=
    ⟨1, mem_filter.mpr ⟨mem_range.mpr (by unfold t; omega), Nat.coprime_one_right _⟩⟩
  have hb : B.Nonempty := by
    refine ⟨t*m+1, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,le_rfl⟩, ?_⟩⟩
    · exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_succ _)
    · rw [add_comm, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _
  let a := A.max' ha
  let b := B.min' hb
  obtain ⟨hat,hca⟩ := mem_filter.mp (A.max'_mem ha)
  obtain ⟨hbt,hcb⟩ := mem_filter.mp (B.min'_mem hb)
  have h₁ : a < t := mem_range.mp hat
  have h₂ : t ≤ b ∧ b ≤ t*m+1 := mem_Icc.mp hbt
  have hi : ∀ w, a < w → w < b → ¬ m.Coprime w := by
    intro w h₁' h₂' hc
    rcases lt_or_ge w t with h | h
    · exact h₁'.not_ge (A.le_max' w (mem_filter.mpr ⟨mem_range.mpr h,hc⟩))
    · exact h₂'.not_ge (B.min'_le w (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨h,h₂'.le.trans h₂.2⟩,hc⟩))
  have hs := subgap_spacing_periodic hm (show a < b by omega) hca hcb hi
  refine ⟨b-t,by omega,?_⟩
  have he : x+(b-t)+m = b := by unfold t at *; omega
  rw [← Nat.coprime_add_self_right, he]
  exact hcb

/-- Enough new primes to cover every lower unit in a window would violate
the later maximum. The lower and upper moduli need not be primorials. -/
theorem reserve_bound {l m : ℕ} (hl : l ∣ m) (hm : 1 < m) (x : ℕ) :
    (m.primeFactors \ l.primeFactors).card <
      ((range (max 2 (maxGap m))).filter (fun i => l.Coprime (x+i))).card := by
  classical
  let U := (range (max 2 (maxGap m))).filter (fun i => l.Coprime (x+i))
  let Q := m.primeFactors \ l.primeFactors
  have hm0 : m ≠ 0 := by omega
  have hl0 := ne_zero_of_dvd_ne_zero hm0 hl
  by_contra! h
  obtain ⟨e⟩ : Nonempty (U ↪ Q) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_coe] using (show U.card ≤ Q.card from h))
  let f : U → ℕ := fun i => e i
  have hf : Function.Injective f := fun _ _ he => e.injective (Subtype.ext he)
  let r := fun p : ℕ =>
    if h : ∃ i : U, f i = p then p - (h.choose.val % p) else x
  have hp : ∀ p ∈ m.primeFactors, Nat.Prime p := fun p h' => (Nat.mem_primeFactors.mp h').1
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset r id m.primeFactors
    (fun p h' => (hp p h').ne_zero)
    (fun p h₁ q h₂ hne => (Nat.coprime_primes (hp p h₁) (hp q h₂)).mpr hne)
  obtain ⟨i,hi,hci⟩ := unit_in_window hm z
  have avoid : ∀ p ∈ m.primeFactors, ¬ p ∣ r p + i := by
    intro p h' hd
    exact (hp p h').coprime_iff_not_dvd.mp (hci.of_dvd_left (Nat.mem_primeFactors.mp h').2.1)
      ((((hz p h').add_right i).dvd_iff (dvd_refl _)).mpr hd)
  have hlow : l.Coprime (x+i) := by
    apply Nat.coprime_of_dvd
    intro p h₁ h₂ hd
    have hne : ¬ ∃ j : U, f j = p := by
      rintro ⟨j,rfl⟩
      exact (mem_sdiff.mp (e j).property).2 (Nat.mem_primeFactors.mpr ⟨h₁,h₂,hl0⟩)
    apply avoid p (Nat.mem_primeFactors.mpr ⟨h₁,h₂.trans hl,hm0⟩)
    simpa only [r, dite_eq_right hne] using hd
  let u : U := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hlow⟩⟩
  have hx : ∃ j : U, f j = f u := ⟨u,rfl⟩
  have he : hx.choose = u := hf hx.choose_spec
  have hq : f u ∈ m.primeFactors := (mem_sdiff.mp (e u).property).1
  apply avoid (f u) hq
  have hpos := (hp (f u) hq).pos
  have heq : r (f u) = f u - i % (f u) := by
    simp only [r, dite_eq_left hx, he, u]
  rw [heq]
  have hmod := Nat.mod_lt i hpos
  have hsum : f u - i % f u + i = f u + f u * (i / f u) := by
    have := Nat.mod_add_div i (f u)
    omega
  rw [hsum]
  exact Nat.dvd_add (dvd_refl _) (dvd_mul_right _ _)

end Obstruction
