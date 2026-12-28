import Mathlib
namespace GP
noncomputable section

theorem means (m : ℕ) (R b : ℕ → ℝ)
    (first : R 0 ≤ b 1)
    (inc : ∀ i, i < m → R i ≤ b (i+1) → R i ≤ R (i+1) ∧ R (i+1) ≤ b (i+1))
    (dec : ∀ i, i < m → b (i+1) ≤ R i → R (i+1) ≤ R i ∧ b (i+1) ≤ R (i+1))
    (persist : ∀ i, 1 ≤ i → i+1 < m → b (i+1) ≤ b i → b (i+2) ≤ b (i+1)) :
    ∃ k : ℕ, k ≤ m ∧ (∀ r : ℕ, r < k → R r ≤ R (r+1)) ∧
      (∀ r : ℕ, k ≤ r → r < m → R (r+1) ≤ R r) := by
  classical
  by_cases ex : ∃ i, i < m ∧ b (i+1) < R i
  · let k := Nat.find ex
    obtain ⟨hk,hlt⟩ : k < m ∧ b (k+1) < R k := Nat.find_spec ex
    have before (r : ℕ) (hr : r < k) : R r ≤ b (r+1) := by
      exact le_of_not_gt fun h => (Nat.find_min ex hr) ⟨by omega,h⟩
    refine ⟨k,hk.le,fun r hr => (inc r (by omega) (before r hr)).1,?_⟩
    have kp : 1 ≤ k := by
      by_contra! h
      rw [show k=0 by omega] at hlt
      exact first.not_gt hlt
    have bk : b (k+1) ≤ b k := by
      have hh := (inc (k-1) (by omega) (before (k-1) (by omega))).2
      rw [Nat.sub_add_cancel kp] at hh
      exact hlt.le.trans hh
    have step (r : ℕ) (hkr : k ≤ r) (hr : r < m) :
        b (r+1) ≤ R r ∧ b (r+1) ≤ b r := by
      induction r,hkr using Nat.le_induction with
      | base => exact ⟨hlt.le,bk⟩
      | succ r hkr ih =>
        obtain ⟨a,c⟩ := ih (by omega)
        have z := persist r (by omega) hr c
        exact ⟨z.trans (dec r (by omega) a).2,z⟩
    exact fun r hkr hr => (dec r hr (step r hkr hr).1).1
  push Not at ex
  exact ⟨m,le_rfl,fun r hr => (inc r hr (ex r hr)).1,fun r h₁ h₂ => by omega⟩

lemma pairing {a b c d : ℝ} (h : b ≤ a) (k : d ≤ c) :
    (a+b)*(c+d) ≤ 2*(a*c+b*d) := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]

lemma bump {a b q : ℝ} (hb : 0 ≤ b) (h : b ≤ a) (hq : 1 ≤ q) :
    a+b ≤ a*q+b/q := by
  have hq' : 0 < q := by linarith
  rw [← sub_le_iff_le_add',le_div_iff₀ hq']
  nlinarith [mul_nonneg (show 0 ≤ a by linarith) (sq_nonneg (q-1)),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hq)]
end
end GP

namespace GP
noncomputable section

lemma combine {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : a/c ≤ b/d) :
    a/c ≤ (a+b)/(c+d) ∧ (a+b)/(c+d) ≤ b/d := by
  rw [div_le_div_iff₀ hc hd] at h
  rw [div_le_div_iff₀ hc (by positivity),div_le_div_iff₀ (by positivity) hd]
  constructor <;> nlinarith

theorem ratios (m : ℕ) (N D : ℕ → ℝ) (pos : ∀ i, 0 < D i)
    (diff : ∀ i, i < m → 0 < D (i+1)-D i)
    (b : ℕ → ℝ) (bdef : ∀ i, i < m → b (i+1) = (N (i+1)-N i)/(D (i+1)-D i))
    (first : N 0 / D 0 ≤ b 1)
    (persist : ∀ i, 1 ≤ i → i+1 < m → b (i+1) ≤ b i → b (i+2) ≤ b (i+1)) :
    ∃ k : ℕ, k ≤ m ∧ (∀ r : ℕ, r < k → N r / D r ≤ N (r+1) / D (r+1)) ∧
      (∀ r : ℕ, k ≤ r → r < m → N (r+1) / D (r+1) ≤ N r / D r) := by
  apply means m (fun i => N i/D i) b first _ _ persist
  · intro i hi h
    rw [bdef i hi] at h ⊢
    simpa only [add_sub_cancel] using combine (pos i) (diff i hi) h
  intro i hi h
  rw [bdef i hi] at h ⊢
  simpa only [sub_add_cancel] using (combine (diff i hi) (pos i) h).symm

lemma decline {x y z u v w K : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h₁ : x*z ≤ K*y^2) (h₂ : K*v^2 ≤ u*w) (h : y/v ≤ x/u) :
    z/w ≤ y/v := by
  rw [div_le_div_iff₀ hv hu] at h
  rw [div_le_div_iff₀ hw hv]
  apply le_of_mul_le_mul_left _ hx
  apply le_of_mul_le_mul_left _ hv
  calc
    _ = v^2*(x*z) := by ring
    _ ≤ v^2*(K*y^2) := by gcongr
    _ = K*v^2*y^2 := by ring
    _ ≤ u*w*y^2 := by gcongr
    _ = y*u*(w*y) := by ring
    _ ≤ x*v*(w*y) := by gcongr
    _ = _ := by ring
end
end GP

namespace GP
noncomputable section
def term (m L : ℕ) (a : ℝ) (i : ℕ) := ((m.choose i:ℝ)*a^i)^L

lemma numerator {m n L : ℕ} {a : ℝ} (ha : 0 < a) (hn : n+2 ≤ m) :
    term m L a n * term m L a (n+2) ≤
      (((n:ℝ)+1)/(n+2))^L * (term m L a (n+1))^2 := by
  unfold term
  rw [← mul_pow,← pow_mul,mul_comm L 2,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have c (k : ℕ) : (m.choose (k+1):ℝ)*(k+1) = (m.choose k:ℝ)*((m-k:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m k
  have p := c n
  have q := c (n+1)
  push_cast at q
  have h : ((m-(n+1):ℕ):ℝ) ≤ ((m-n:ℕ):ℝ) := by exact_mod_cast (show m-(n+1) ≤ m-n by omega)
  have hh : (m.choose n:ℝ)*m.choose (n+2) ≤ ((n:ℝ)+1)/(n+2)*(m.choose (n+1):ℝ)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    calc
      _ = (m.choose n:ℝ)*((m.choose (n+1):ℝ)*((m-(n+1):ℕ):ℝ)) := by rw [← q]; ring
      _ ≤ (m.choose n:ℝ)*((m.choose (n+1):ℝ)*((m-n:ℕ):ℝ)) := by gcongr
      _ = _ := by linear_combination -(m.choose (n+1):ℝ)*p
  convert mul_le_mul_of_nonneg_right hh (sq_nonneg (a^(n+1))) using 1 <;> ring
end
end GP

open Finset
namespace GP
noncomputable section

def row (L : ℕ) (a : ℝ) (n : ℕ) := ∑ i ∈ range (n+1), term n L a i
def jump (L : ℕ) (a : ℝ) (n : ℕ) := row L a n - row L a (n-1)

lemma row_pos (L : ℕ) {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < row L a n := by
  apply sum_pos'
  · intro i _
    unfold term
    positivity
  exact ⟨0,by simp,by simp [term]⟩

lemma jump_pos (L : ℕ) {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < jump L a (n+1) := by
  simp only [jump,Nat.add_sub_cancel,row,sum_range_succ _ (n+1),sub_pos]
  apply lt_add_of_le_of_pos
  · apply sum_le_sum
    intro i _
    unfold term
    have h := Nat.choose_le_choose i (show n ≤ n+1 by omega)
    gcongr
  simp [term]
  positivity

lemma reduction {L m : ℕ} {a : ℝ} (ha : 0 < a) (hm : 0 < m)
    (main : ∀ i : ℕ, 1 ≤ i → i+2 ≤ m →
      (((i:ℝ)+1)/(i+2))^L * (jump L a (i+1))^2 ≤ jump L a i * jump L a (i+2)) :
    let R := fun n => (∑ i ∈ range (n+1), term m L a i) / row L a n
    ∃ k : ℕ, k ≤ m ∧ (∀ r : ℕ, r < k → R r ≤ R (r+1)) ∧
      (∀ r : ℕ, k ≤ r → r < m → R (r+1) ≤ R r) := by
  intro R
  apply ratios m (fun n => ∑ i ∈ range (n+1), term m L a i) (row L a) (row_pos L ha)
    (fun i _ => jump_pos L ha i) (fun i => term m L a i / jump L a i)
  · intro i _
    rw [sum_range_succ _ (i+1)]
    simp [jump]
  · have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hz : 0 < a^L := by positivity
    simp [term,jump,row,sum_range_succ,mul_pow]
    rw [mul_div_cancel_right₀ _ hz.ne']
    exact one_le_pow₀ h
  intro i hi hl h
  have ht : 0 < term m L a i := by
    have := Nat.choose_pos (show i ≤ m by omega)
    unfold term
    positivity
  have ht' : 0 < term m L a (i+1) := by
    have := Nat.choose_pos (show i+1 ≤ m by omega)
    unfold term
    positivity
  have hp : 0 < jump L a i := by
    simpa [Nat.sub_add_cancel hi] using jump_pos L ha (i-1)
  exact decline ht ht' hp (jump_pos L ha i) (jump_pos L ha (i+1))
    (numerator ha (by omega)) (main i hi (by omega)) h
end
end GP

open Finset
namespace GP
noncomputable section

lemma pair_sum (s t : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ)
    (A B C : ℕ → ℝ) (K : ℝ)
    (ha : ∀ i, 0 ≤ A i) (hc : ∀ i, 0 ≤ C i)
    (flip : ∀ p ∈ s, Prod.swap p ∈ s)
    (hf : ∀ p ∈ s, f p ∈ t) (hi : Set.InjOn f s)
    (h : ∀ p ∈ s, 2*K*(B p.1*B p.2) ≤ A (f p).1*C (f p).2 +
      A (f p.swap).1*C (f p.swap).2) :
    K*(∑ p ∈ s, B p.1*B p.2) ≤ ∑ p ∈ t, A p.1*C p.2 := by
  let g := fun p => A (f p).1*C (f p).2
  have he : ∑ p ∈ s, g p.swap = ∑ p ∈ s, g p := by
    apply sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
    · intros; rfl
    · intros; rfl
    · intros; rfl
    · exact flip
    · exact flip
  have h₁ := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,show (∑ p ∈ s, A (f p.swap).1*C (f p.swap).2) =
      ∑ p ∈ s, g p from he] at h₁
  have h₂ : ∑ p ∈ s, g p ≤ ∑ p ∈ t, A p.1*C p.2 := by
    have hs := image_subset_iff.mpr hf
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (ha p.1) (hc p.2)))
    rw [sum_image hi]
  dsimp [g] at h₁ h₂
  linarith

def shift (n : ℕ) (p : ℕ × ℕ) := if p.1+p.2 ≤ n then p else (p.1-1,p.2+1)

lemma shift_inj (n : ℕ) : Set.InjOn (shift n) (↑(Icc 1 n ×ˢ Icc 1 n) : Set (ℕ × ℕ)) := by
  rintro ⟨x,y⟩ h ⟨u,v⟩ k e
  simp only [mem_coe,mem_product,mem_Icc] at h k
  unfold shift at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e ⊢ <;> omega

lemma shift_maps (n : ℕ) (p : ℕ × ℕ) (h : p ∈ Icc 1 n ×ˢ Icc 1 n) :
    shift n p ∈ Icc 0 (n-1) ×ˢ Icc 0 (n+1) := by
  simp only [mem_product,mem_Icc] at h
  unfold shift
  split <;> simp only [mem_product,mem_Icc] <;> omega
end
end GP

open Finset
namespace GP
noncomputable section
def diff (n L : ℕ) (a : ℝ) (i : ℕ) := term n L a i - term (n-1) L a i

lemma diff_nn (n L : ℕ) {a : ℝ} (ha : 0 < a) (i : ℕ) : 0 ≤ diff n L a i := by
  have := Nat.choose_le_choose i (Nat.sub_le n 1)
  unfold diff term
  rw [sub_nonneg]
  gcongr

lemma expand {n L : ℕ} (hn : 1 ≤ n) (hl : 0 < L) (a : ℝ) :
    jump L a n = ∑ i ∈ Icc 0 n, diff n L a i := by
  have he : Icc 0 n = range (n+1) := by ext; simp
  unfold jump row diff
  rw [he,sum_sub_distrib,sum_range_succ (term (n-1) L a) n]
  rw [Nat.sub_add_cancel hn]
  have h : n-1 < n := by omega
  simp [term,Nat.choose_eq_zero_of_lt h,zero_pow hl.ne']

lemma expand' {n L : ℕ} (hn : 1 ≤ n) (hl : 0 < L) (a : ℝ) :
    jump L a n = ∑ i ∈ Icc 1 n, diff n L a i := by
  rw [expand hn hl]
  have he : Icc 0 n = insert 0 (Icc 1 n) := by ext; simp; omega
  rw [he,sum_insert (by simp)]
  simp [diff,term]

lemma bound {n L : ℕ} {a K : ℝ} (hn : 2 ≤ n) (hl : 0 < L) (ha : 0 < a)
    (h : ∀ p ∈ Icc 1 n ×ˢ Icc 1 n,
      2*K*(diff n L a p.1*diff n L a p.2) ≤
        diff (n-1) L a (shift n p).1 * diff (n+1) L a (shift n p).2 +
        diff (n-1) L a (shift n p.swap).1 * diff (n+1) L a (shift n p.swap).2) :
    K*(jump L a n)^2 ≤ jump L a (n-1) * jump L a (n+1) := by
  have hp := pair_sum _ _ _ _ _ _ _ (diff_nn _ _ ha) (diff_nn _ _ ha)
    (fun p hp => mem_product.mpr (mem_product.mp hp).symm) (shift_maps n) (shift_inj n) h
  rw [expand' (by omega : 1 ≤ n) hl,expand (by omega : 1 ≤ n-1) hl,
    expand (by omega : 1 ≤ n+1) hl,sq]
  simpa only [sum_product,sum_mul_sum] using hp
end
end GP

namespace GP
noncomputable section
open Finset
def S (m : ℕ) (x : ℝ) := ∑ i ∈ range m, x^i

lemma Sge (m : ℕ) {x : ℝ} (h : 0 ≤ x) : (m+1:ℝ)^2*x^m ≤ (S (m+1) x)^2 := by
  have hsum : (m+1:ℝ)*Real.sqrt (x^m) ≤ S (m+1) x := by
    have he : ∑ i ∈ range (m+1), x^(m-i) = S (m+1) x := by
      simpa only [S,Nat.add_sub_cancel] using sum_range_reflect (fun i => x^i) (m+1)
    have ht : ∑ _i ∈ range (m+1), 2*Real.sqrt (x^m) ≤
        ∑ i ∈ range (m+1), (x^i+x^(m-i)) := by
      apply sum_le_sum
      intro i hi
      have he' : x^m = x^i*x^(m-i) := by rw [← pow_add,Nat.add_sub_of_le (by simpa using hi)]
      rw [he',Real.sqrt_mul (by positivity)]
      nlinarith [sq_nonneg (Real.sqrt (x^i)-Real.sqrt (x^(m-i))),
        Real.sq_sqrt (by positivity : 0 ≤ x^i),Real.sq_sqrt (by positivity : 0 ≤ x^(m-i))]
    rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,he] at ht
    push_cast at ht
    unfold S at *
    linarith
  have hs := pow_le_pow_left₀ (by positivity) hsum 2
  rwa [mul_pow,Real.sq_sqrt (by positivity)] at hs

lemma Sbound (m : ℕ) {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 1) :
    (m+1:ℝ)*(m+1+x^(m+2))*x^m ≤ (S (m+2) x)^2 := by
  have ha := Sge m h
  have hb : (m+1:ℝ)*x^(m+1) ≤ S (m+1) x := by
    have hs := sum_le_sum (s:=range (m+1)) (f:=fun _ => x^(m+1)) (g:=fun i => x^i)
      (fun i hi => pow_le_pow_of_le_one h hu (mem_range.mp hi).le)
    simpa [S] using hs
  rw [show S (m+2) x = S (m+1) x + x^(m+1) from sum_range_succ _ _]
  have hc := mul_le_mul_of_nonneg_right hb (pow_nonneg h (m+1))
  ring_nf at ha hc ⊢
  linarith [show 0 ≤ x*x^m*S (1+m) x by unfold S; positivity, show 0 ≤ x^2*x^(m*2) by positivity]
end
end GP

namespace GP
noncomputable section
open Real

def slope (m : ℕ) (x : ℝ) := ((m:ℝ)+2)*x^(m+1)/(1-x^(m+2))
def second (m : ℕ) (x : ℝ) := ((m:ℝ)+2)*x^m*((m:ℝ)+1+x^(m+2))/(1-x^(m+2))^2

lemma hslope (m : ℕ) {v : ℝ} (h : 0 ≤ v) (u : v < 1) :
    HasDerivAt (slope m) (second m v) v := by
  have hp := sub_pos.mpr (pow_lt_one₀ h u (by omega : m+2 ≠ 0))
  have h₁ := ((hasDerivAt_id' v).pow (m+1)).const_mul ((m:ℝ)+2)
  have h₂ := ((hasDerivAt_id' v).pow (m+2)).const_sub 1
  convert h₁.div h₂ hp.ne' using 1
  · rfl
  unfold second
  simp only [Pi.pow_apply,show m+2-1=m+1 by omega,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

lemma second_le {m : ℕ} (hm : 1 ≤ m) {v : ℝ} (h : 0 ≤ v) (u : v < 1) :
    (1-v)^2 * second m v ≤ ((m:ℝ)+2)/2 := by
  have hp := sub_pos.mpr (pow_lt_one₀ h u (by omega : m+2 ≠ 0))
  have he : 1-v^(m+2) = (1-v)*S (m+2) v := by
    unfold S
    linear_combination mul_geom_sum v (m+2)
  have hb := Sbound m h u.le
  have h₂ : (2:ℝ) ≤ m+1 := by exact_mod_cast (show 2 ≤ m+1 by omega)
  have hc : 2*((m:ℝ)+1+v^(m+2))*v^m ≤ (S (m+2) v)^2 :=
    le_trans (by gcongr) hb
  unfold second
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),he,mul_pow]
  convert mul_le_mul_of_nonneg_left hc (show 0 ≤ (1-v)^2*(((m:ℝ)+2)/2) by positivity) using 1 <;> ring
end
end GP

namespace GP
noncomputable section
open Real Set
def potential (m : ℕ) (v : ℝ) :=
  log (1-v^(m+2)) - ((m:ℝ)+2)/2 * log (1-v)
def velocity (m : ℕ) (v : ℝ) :=
  -slope m v + ((m:ℝ)+2)/2 / (1-v)
def accel (m : ℕ) (v : ℝ) :=
  -second m v + ((m:ℝ)+2)/2 / (1-v)^2

lemma pot_diff (m : ℕ) {v : ℝ} (h : 0 ≤ v) (u : v < 1) :
    HasDerivAt (potential m) (velocity m v) v := by
  have hp := sub_pos.mpr (pow_lt_one₀ h u (by omega : m+2 ≠ 0))
  have d₁ := (((hasDerivAt_id' v).pow (m+2)).const_sub 1).log hp.ne'
  have d₂ := (((hasDerivAt_id' v).const_sub 1).log (sub_pos.mpr u).ne').const_mul (((m:ℝ)+2)/2)
  convert d₁.sub d₂ using 1 <;> try rfl
  unfold velocity slope
  push_cast
  simp only [Pi.pow_apply]
  ring

lemma vel_diff (m : ℕ) {v : ℝ} (h : 0 ≤ v) (u : v < 1) :
    HasDerivAt (velocity m) (accel m v) v := by
  have d := (hasDerivAt_const v (((m:ℝ)+2)/2)).div ((hasDerivAt_id' v).const_sub 1)
    (sub_pos.mpr u).ne'
  convert (hslope m h u).neg.add d using 1 <;> try rfl
  unfold accel
  ring

lemma pot_convex {m : ℕ} (hm : 1 ≤ m) : ConvexOn ℝ (Ico 0 1) (potential m) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=velocity m) (f'':=accel m)
    (convex_Ico _ _)
  · exact fun v hv => (pot_diff m hv.1 hv.2).continuousAt.continuousWithinAt
  · intro v hv
    have e := interior_subset hv
    exact (pot_diff m e.1 e.2).hasDerivWithinAt
  · intro v hv
    have e := interior_subset hv
    exact (vel_diff m e.1 e.2).hasDerivWithinAt
  intro v hv
  have e := interior_subset hv
  have hp := sub_pos.mpr e.2
  unfold accel
  rw [add_comm,← sub_eq_add_neg,sub_nonneg,le_div_iff₀ (by positivity),mul_comm]
  exact second_le hm e.1 e.2
end
end GP

namespace GP
noncomputable section
open Real

lemma mid {m : ℕ} (hm : 1 ≤ m) {u v w r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u < 1) (hv' : v < 1) (hw : w < 1)
    (h : (u+v)/2 ≤ w) (hr : 0 < r)
    (gap : r^2*(1-(u+v)/2)^2 ≤ (1-u)*(1-v)) :
    r^(m+2)*(1-w^(m+2))^2 ≤ (1-u^(m+2))*(1-v^(m+2)) := by
  let z := (u+v)/2
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z < 1 := h.trans_lt hw
  have hwp := sub_pos.mpr (pow_lt_one₀ (hz.trans h) hw (by omega : m+2 ≠ 0))
  have hup := sub_pos.mpr (pow_lt_one₀ hu hu' (by omega : m+2 ≠ 0))
  have hvp := sub_pos.mpr (pow_lt_one₀ hv hv' (by omega : m+2 ≠ 0))
  have hzp := sub_pos.mpr (pow_lt_one₀ hz hz' (by omega : m+2 ≠ 0))
  have hf : 2*potential m z ≤ potential m u + potential m v := by
    have t := (pot_convex hm).2 (show u ∈ Set.Ico (0:ℝ) 1 from ⟨hu,hu'⟩)
      (show v ∈ Set.Ico (0:ℝ) 1 from ⟨hv,hv'⟩)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul,show 1/2*u+1/2*v=z by unfold z; ring] at t
    linarith
  have hl := log_le_log (by change 0 < r^2*(1-z)^2; have := sub_pos.mpr hz'; positivity) gap
  have pu := sub_pos.mpr hu'
  have pv := sub_pos.mpr hv'
  have pz := sub_pos.mpr hz'
  change log (r^2*(1-z)^2) ≤ _ at hl
  rw [log_mul (by positivity) (by positivity),log_mul pu.ne' pv.ne',log_pow,log_pow] at hl
  have hc := log_le_log hwp (sub_le_sub_left (pow_le_pow_left₀ hz h (m+2)) 1)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul hup.ne' hvp.ne',log_pow,log_pow]
  unfold potential at hf
  push_cast at hl ⊢
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (m:ℝ)+2 by positivity)]
end
end GP

namespace GP
noncomputable section

lemma factor {n : ℝ} (hn : 3 ≤ n) :
    (n*(n+2)/(n+1)^2)^2 ≤ (n-1)*(n+1)/n^2 := by
  have hp : 0 < n := by linarith
  field_simp
  have h : 0 ≤ n-3 := by linarith
  have t : 0 ≤ (n-3)^4+12*(n-3)^3+49*(n-3)^2+74*(n-3)+23 := by positivity
  linarith

lemma gap {n w : ℝ} (hn : 3 ≤ n) (hw : w < n) :
    let u := (w-1)/(n-1)
    let v := (w+1)/(n+1)
    (u+v)/2 ≤ w/n ∧
    (n*(n+2)/(n+1)^2)^2 * (1-(u+v)/2)^2 ≤ (1-u)*(1-v) := by
  have hp : 0 < n := by linarith
  have hq : 0 < n-1 := by linarith
  intro u v
  constructor
  · unfold u v
    field_simp
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right (factor hn) (sq_nonneg _))
  apply le_of_eq
  unfold u v
  field_simp
  ring
end
end GP

namespace GP
noncomputable section

lemma low_two {n w : ℝ} (hn : 2 ≤ n) (hw : 1 ≤ w) (_h : w < n) :
    (n*(n+2)/(n+1)^2)^2 * (1-(w/n)^2)^2 ≤
    (1-((w-1)/(n-1))^2)*(1-((w+1)/(n+1))^2) := by
  have hp : 0 < n := by linarith
  have hq : 0 < n-1 := by linarith
  have ht : 0 < n+w := by linarith
  have hs : 1-4/(n+1)^2 ≤ 1-4/(n+w)^2 := by gcongr
  have he : 0 ≤ 4/((n-1)*(n+2)^2) := by positivity
  have hv : 0 ≤ (n*(n+2)/(n+1)^2)^2 * (1-(w/n)^2)^2 := by positivity
  calc
    _ ≤ (n*(n+2)/(n+1)^2)^2 * (1-(w/n)^2)^2 * (1+4/((n-1)*(n+2)^2)) := by nlinarith
    _ = (1-4/(n+1)^2) * ((n-w)*(n+w)/((n-1)*(n+1)))^2 := by field_simp; ring
    _ ≤ (1-4/(n+w)^2) * ((n-w)*(n+w)/((n-1)*(n+1)))^2 :=
      mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by field_simp; ring

lemma low {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) (h : w < n) {L : ℕ} (hl : 2 ≤ L) :
    ((n:ℝ)*(n+2)/(n+1)^2)^L * (1-((w:ℝ)/n)^L)^2 ≤
    (1-(((w:ℝ)-1)/(n-1))^L)*(1-(((w:ℝ)+1)/(n+1))^L) := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ w := by exact_mod_cast hw
  have c : (w:ℝ) < n := by exact_mod_cast h
  by_cases he : L = 2
  · subst L
    exact low_two a b c
  obtain ⟨m,rfl⟩ : ∃ m, L=m+2 := ⟨L-2,by omega⟩
  by_cases h₂ : n = 2
  · subst n
    have : w = 1 := by omega
    subst w
    have hm : 3 ≤ m+2 := by omega
    have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num) hm
    have f := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) hm
    have g := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=m+2)
    norm_num [show (2:ℝ)*(2+2)=8 by norm_num]
    nlinarith [mul_le_of_le_one_right (show 0 ≤ (8/9:ℝ)^(m+2) by positivity)
      (show (1-(1/2:ℝ)^(m+2))^2 ≤ 1 by nlinarith [show 0 ≤ (1/2:ℝ)^(m+2) by positivity])]
  have hd : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  obtain ⟨i,j⟩ := gap hd c
  have hp : 0 < (n:ℝ)-1 := by linarith
  apply mid (by omega : 1 ≤ m) _ _ _ _ _ i (by positivity) j
  · exact div_nonneg (by linarith) hp.le
  · positivity
  · rw [div_lt_iff₀ hp]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith
end
end GP

open Finset
namespace GP
noncomputable section

lemma power_order (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    x^m*S (m+1) y ≤ y^m*S (m+1) x := by
  unfold S
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have e : m-i+i=m := Nat.sub_add_cancel (by simpa using hi)
  calc
    _ = x^(m-i)*(x^i*y^i) := by rw [← mul_assoc,← pow_add,e]
    _ ≤ y^(m-i)*(x^i*y^i) := by have := hx.trans hy; gcongr
    _ = _ := by rw [mul_comm (x^i),← mul_assoc,← pow_add,e]

lemma slope_order (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) :
    (1-x)*slope m x ≤ (1-y)*slope m y := by
  have hx' := h.trans_lt hy
  have hy' := hx.trans h
  have hx0 := sub_pos.mpr hx'
  have hy0 := sub_pos.mpr hy
  have h₁ := sub_pos.mpr (pow_lt_one₀ hx hx' (by omega : m+2 ≠ 0))
  have h₂ := sub_pos.mpr (pow_lt_one₀ hy' hy (by omega : m+2 ≠ 0))
  have he (v : ℝ) : 1-v^(m+2) = (1-v)*S (m+2) v := by
    unfold S
    linear_combination mul_geom_sum v (m+2)
  unfold slope
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ h₁ h₂,he x,he y]
  convert mul_le_mul_of_nonneg_left (power_order (m+1) hx h)
    (show 0 ≤ (1-x)*(1-y)*((m:ℝ)+2) by positivity) using 1 <;> ring

def corr (m : ℕ) (n t w : ℝ) := (1-((w+t)/(n+t))^(m+2))/(1-(w/n)^(m+2))

lemma deriv_corr (m : ℕ) {n t w : ℝ} (hn : 0 < n) (ht : 0 < n+t)
    (hw : 0 ≤ w) (hw' : 0 ≤ w+t) (h : w < n) :
    HasDerivAt (corr m n t)
      (corr m n t w * ((1-w/n)*slope m (w/n) - (1-(w+t)/(n+t))*slope m ((w+t)/(n+t))) /
        (n-w)) w := by
  have h₁ := sub_pos.mpr (pow_lt_one₀ (div_nonneg hw hn.le)
    ((div_lt_one hn).mpr h) (by omega : m+2 ≠ 0))
  have h₂ := sub_pos.mpr (pow_lt_one₀ (div_nonneg hw' ht.le)
    ((div_lt_one ht).mpr (by linarith)) (by omega : m+2 ≠ 0))
  have h₃ := sub_pos.mpr h
  have a := ((((hasDerivAt_id' w).add_const t).div_const (n+t)).pow (m+2)).const_sub 1
  have b := (((hasDerivAt_id' w).div_const n).pow (m+2)).const_sub 1
  convert a.div b h₁.ne' using 1
  · rfl
  unfold slope corr
  simp only [Pi.pow_apply,show m+2-1=m+1 by omega,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring
end
end GP

namespace GP
noncomputable section
open Set

lemma corr_pos (m : ℕ) {n t w : ℝ} (hn : 0 < n) (ht : 0 < n+t)
    (hw : 0 ≤ w) (hw' : 0 ≤ w+t) (h : w < n) : 0 < corr m n t w := by
  exact div_pos (sub_pos.mpr (pow_lt_one₀ (div_nonneg hw' ht.le)
    ((div_lt_one ht).mpr (by linarith)) (by omega : m+2 ≠ 0)))
    (sub_pos.mpr (pow_lt_one₀ (div_nonneg hw hn.le)
    ((div_lt_one hn).mpr h) (by omega : m+2 ≠ 0)))

lemma order_corr (m : ℕ) {n : ℝ} (hn : 2 ≤ n) :
    MonotoneOn (corr m n (-1)) (Ico 1 n) ∧ AntitoneOn (corr m n 1) (Ico 1 n) := by
  have hn' : 0 < n := by linarith
  have hd (t : ℝ) (ht : -1 ≤ t) : DifferentiableOn ℝ (corr m n t) (Ico 1 n) :=
    fun w hw => (deriv_corr m hn' (by linarith : 0 < n+t)
      (show 0 ≤ w by linarith [hw.1]) (by linarith [hw.1]) hw.2).differentiableAt.differentiableWithinAt
  constructor
  · have d := hd (-1) le_rfl
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _) d.continuousOn (d.mono interior_subset)
    intro w hw
    obtain ⟨a,b⟩ := interior_subset hw
    have e : 0 < n + -1 := by linarith
    have h : 0 ≤ w := by linarith
    have g : 0 ≤ w + -1 := by linarith
    rw [(deriv_corr m hn' e h g b).deriv]
    apply div_nonneg (mul_nonneg (corr_pos m hn' e h g b).le _) (sub_nonneg.mpr b.le)
    apply sub_nonneg.mpr
    exact slope_order m (div_nonneg g e.le) (by rw [div_le_div_iff₀ e hn']; linarith) ((div_lt_one hn').mpr b)
  have d := hd 1 (by norm_num)
  apply antitoneOn_of_deriv_nonpos (convex_Ico _ _) d.continuousOn (d.mono interior_subset)
  intro w hw
  obtain ⟨a,b⟩ := interior_subset hw
  have e : 0 < n + 1 := by linarith
  have h : 0 ≤ w := by linarith
  have g : 0 ≤ w + 1 := by linarith
  rw [(deriv_corr m hn' e h g b).deriv]
  apply div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (corr_pos m hn' e h g b).le _) (sub_nonneg.mpr b.le)
  apply sub_nonpos.mpr
  exact slope_order m (div_nonneg h hn'.le) (by rw [div_le_div_iff₀ hn' e]; linarith)
    ((div_lt_one e).mpr (by linarith))
end
end GP

namespace GP
noncomputable section

lemma avgpow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (L : ℕ) :
    2*((x+y)/2)^L ≤ x^L+y^L := by
  induction L with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ,pow_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ (x+y)/2 by positivity)
    rcases le_total x y with e|e
    · linarith [pairing (pow_le_pow_left₀ hx e m) e]
    linarith [pairing (pow_le_pow_left₀ hy e m) e]

lemma avginv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (L : ℕ) :
    2*(1/((x+y)/2))^L ≤ (1/x)^L+(1/y)^L := by
  apply le_trans _ (avgpow (by positivity) (by positivity) L)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  nlinarith [sq_nonneg (x-y)]

lemma avgprod {x y a b u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : y ≤ x) (k : b ≤ a) (p : 2*u ≤ x+y) (q : 2*v ≤ a+b) :
    2*(u*v) ≤ x*a + y*b := by
  have z := mul_le_mul p q (by positivity) (by linarith)
  linarith [pairing h k]

lemma highavg {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : y ≤ x) (m : ℕ) :
    let s := (x+y)/2
    2*(s^m*(s^2-1)) ≤ x^m*(x^2-1)+y^m*(y^2-1) := by
  intro s
  have hs : 1 ≤ s := by unfold s; linarith
  have ht : 0 ≤ s := by linarith
  have h₁ : 0 ≤ x := by linarith
  have h₂ : 0 ≤ y := by linarith
  apply avgprod (pow_nonneg ht _) (by nlinarith) (by gcongr) (by gcongr)
    (avgpow h₁ h₂ m)
  unfold s
  nlinarith [sq_nonneg (x-y)]
end
end GP

open Finset Real
namespace GP
noncomputable section

lemma cs (L : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z^2 ≤ x*y) :
    S L z ^2 ≤ S L x * S L y := by
  have hc := sum_mul_sq_le_sq_mul_sq (range L) (fun i => √(x^i)) (fun i => √(y^i))
  simp only [Real.sq_sqrt (pow_nonneg hx _),Real.sq_sqrt (pow_nonneg hy _)] at hc
  apply le_trans _ hc
  apply pow_le_pow_left₀ (by unfold S; positivity)
  apply sum_le_sum
  intro i _
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [
    ← mul_pow,← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h i

lemma decomp (m : ℕ) (x : ℝ) :
    1-x^(m+1) = (1-x)*S (m+1) x := by
  unfold S
  linear_combination mul_geom_sum x (m+1)

lemma high {n w : ℝ} (hn : 2 ≤ n) (hw : 1 ≤ w) (h : w ≤ n) (m : ℕ) :
    (1-1/w^2)*(1-((n-w)/n)^(m+1))^2 ≤
      (1-((n-w)/(n-1))^(m+1))*(1-((n-w)/(n+1))^(m+1)) := by
  have hp : 0 < n := by linarith
  have hq : 0 < n-1 := by linarith
  have ht : 0 < w := by linarith
  have hd := sub_nonneg.mpr h
  have hs := cs (m+1) (show 0 ≤ (n-w)/(n-1) by positivity)
    (show 0 ≤ (n-w)/(n+1) by positivity) (show 0 ≤ (n-w)/n by positivity)
    (by field_simp; nlinarith [sq_nonneg (n-w)])
  have hf : (1-1/w^2)*(1-(n-w)/n)^2 ≤ (1-(n-w)/(n-1))*(1-(n-w)/(n+1)) := by
    field_simp
    linarith [mul_nonneg (show 0 ≤ w^2-1 by nlinarith) (sq_nonneg w)]
  rw [decomp,decomp,decomp,mul_pow,← mul_assoc]
  rw [mul_mul_mul_comm (1-(n-w)/(n-1))]
  apply mul_le_mul hf hs (sq_nonneg _) _
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one hq).mpr (by linarith)))
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
end
end GP

namespace GP
noncomputable section

lemma paired_low {a b c d X Y U T : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : b ≤ a) (hcd : c ≤ d) (hxy : Y ≤ X)
    (hu : 0 ≤ U) (ht : 0 ≤ T) (hl : 2*U ≤ X+Y)
    (h₁ : T ≤ a*c) (h₂ : T ≤ b*d) :
    2*(U*T) ≤ X*(a*d)+Y*(b*c) := by
  apply avgprod hu ht hxy (mul_le_mul hab hcd hc ha) hl
  have e := mul_le_mul h₁ h₂ ht (mul_nonneg ha hc)
  have m : 0 ≤ a*d+b*c := by positivity
  nlinarith [sq_nonneg (a*d-b*c)]

lemma paired_high {a b c d X Y U V : ℝ}
    (hc : 0 < c) (hcd : c ≤ d) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hv : 0 ≤ V) (hxy : Y*V ≤ X*U)
    (h₁ : U ≤ a*c) (h₂ : V ≤ b*d) :
    X*U+Y*V ≤ X*(a*d)+Y*(b*c) := by
  have hd := hc.trans_le hcd
  apply le_trans (bump (mul_nonneg hy hv) hxy ((one_le_div hc).mpr hcd))
  apply add_le_add
  · apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hx)
      (show 0 ≤ d/c by positivity))
    exact le_of_eq (by field_simp)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hy)
      (show 0 ≤ d/c by positivity))
  exact le_of_eq (by field_simp)
end
end GP

namespace GP
noncomputable section

lemma high_base {n : ℝ} (hn : 2 ≤ n) :
    (n^2/(n+1)^2)^2 ≤ ((n+1)/(n+3))^2 * (1-4/(n+1)^2) := by
  have hp : 0 < n := by linarith
  have h : 0 ≤ n-2 := by linarith
  have u : 0 ≤ 2*(n-2)^3+10*(n-2)^2+13*(n-2)+1 := by positivity
  field_simp
  linarith [mul_nonneg u (by positivity : 0 ≤ n+3)]

lemma high_scale {n s : ℝ} (hn : 2 ≤ n) (hs : n+1 ≤ 2*s) (m : ℕ) :
    (n^2/(n+1)^2)^(m+2) ≤ (s^m*(s^2-1)) * (1/(s+1))^(m+2) := by
  have hp : 0 < n := by linarith
  have ht : 1 ≤ s := by linarith
  have hz : 0 < s := by linarith
  have h₁ : n^2/(n+1)^2 ≤ (n+1)/(n+3) := by field_simp; nlinarith
  have h₂ : (n+1)/(n+3) ≤ s/(s+1) := by field_simp; linarith
  have h₃ : 1-4/(n+1)^2 ≤ 1-1/s^2 := by
    apply sub_le_sub_left
    field_simp
    nlinarith
  rw [pow_add]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (h₁.trans h₂) m)
    ((high_base hn).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 2) h₃
      (by rw [sub_nonneg,div_le_iff₀ (by positivity)]; nlinarith) (by positivity)))
    (by positivity) (by positivity))
  apply le_of_eq
  rw [div_pow,div_pow,div_pow,one_pow,pow_add (s+1)]
  field_simp

lemma low_scale {n s : ℝ} (hn : 2 ≤ n) (hs : n ≤ 2*s) (L : ℕ) :
    (n^2/(n+1)^2)^L ≤ (s^L*(1/(s+1))^L)*(n*(n+2)/(n+1)^2)^L := by
  have hp : 0 < n := by linarith
  have ht : 0 < s := by linarith
  rw [← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  field_simp
  nlinarith
end
end GP

namespace GP
noncomputable section

lemma low_pair {n x y a b c d : ℝ} (hn : 2 ≤ n) (h : y ≤ x) (hy : 1 ≤ y)
    (hs : n ≤ x+y) (L : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : b ≤ a) (hcd : c ≤ d)
    (h₁ : (n*(n+2)/(n+1)^2)^L ≤ a*c) (h₂ : (n*(n+2)/(n+1)^2)^L ≤ b*d) :
    2*(n^2/(n+1)^2)^L ≤ (x/(y+1))^L*(a*d)+(y/(x+1))^L*(b*c) := by
  have hp : 0 < n := by linarith
  have hx : 0 < x := by linarith
  have ht : 0 < y := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (low_scale hn (s:=(x+y)/2) (by linarith) L) (by norm_num))
  apply paired_low ha hb hc hd hab hcd _ (by positivity) (by positivity) _ h₁ h₂
  · gcongr
  rw [div_eq_mul_one_div x,div_eq_mul_one_div y,mul_pow,mul_pow]
  apply avgprod (by positivity) (by positivity) (by gcongr) (by gcongr) (avgpow hx.le ht.le L)
  convert avginv (show 0 < y+1 by positivity) (show 0 < x+1 by positivity) L using 2
  ring

lemma high_pair {n x y a b c d : ℝ} (hn : 2 ≤ n) (h : y ≤ x) (hy : 1 ≤ y)
    (hs : n+1 ≤ x+y) (m : ℕ)
    (hc : 0 < c) (hcd : c ≤ d) (h₁ : 1-1/x^2 ≤ a*c) (h₂ : 1-1/y^2 ≤ b*d) :
    2*(n^2/(n+1)^2)^(m+2) ≤
      (x/(y+1))^(m+2)*(a*d)+(y/(x+1))^(m+2)*(b*c) := by
  have hx : 0 < x := by linarith
  have ht : 0 < y := by linarith
  have hu : 0 ≤ 1-1/y^2 := by rw [sub_nonneg,div_le_iff₀ (by positivity)]; nlinarith
  have he (u v : ℝ) (hp : 0 < u) :
      (u/(v+1))^(m+2)*(1-1/u^2) = u^m*(u^2-1)*(1/(v+1))^(m+2) := by
    rw [div_pow,div_pow,pow_add u,one_pow]
    field_simp
  apply le_trans _ (paired_high hc hcd (by positivity) (by positivity) hu _ h₁ h₂)
  · rw [he x y hx,he y x ht]
    apply le_trans (mul_le_mul_of_nonneg_left (high_scale hn (s:=(x+y)/2) (by linarith) m) (by norm_num))
    have hxy : 1 ≤ (x+y)/2 := by linarith
    have hyy : 0 ≤ y^2-1 := by nlinarith
    have hu' : 0 ≤ ((x+y)/2)^2-1 := by nlinarith
    apply avgprod (mul_nonneg (by positivity) hu') (by positivity) (by gcongr) (by gcongr)
      (highavg (hy.trans h) hy h m)
    convert avginv (show 0 < y+1 by positivity) (show 0 < x+1 by positivity) (m+2) using 2
    ring
  gcongr
end
end GP

namespace GP
noncomputable section
def up (L : ℕ) (n t w : ℝ) := (1-((n-w)/(n+t))^L)/(1-((n-w)/n)^L)

lemma up_order {n x y : ℝ} (hn : 2 ≤ n) (h : y ≤ x) (hy : 1 ≤ y) (hx : x ≤ n)
    {L : ℕ} (hl : 0 < L) : 0 < up L n 1 x ∧ up L n 1 x ≤ up L n 1 y := by
  have hp : 0 < n := by linarith
  have hq : 0 < n+1 := by linarith
  have e (z : ℝ) (hz : 1 ≤ z) (hu : z ≤ n) :
      0 < 1-((n-z)/n)^L :=
    sub_pos.mpr (pow_lt_one₀ (div_nonneg (sub_nonneg.mpr hu) hp.le)
      ((div_lt_one hp).mpr (by linarith)) hl.ne')
  have hu := e x (hy.trans h) hx
  have hv := e y hy (h.trans hx)
  have h₁ : 0 ≤ n-x := by linarith
  have h₂ : 0 ≤ n-y := by linarith
  constructor
  · exact div_pos (sub_pos.mpr (pow_lt_one₀ (div_nonneg h₁ hq.le)
      ((div_lt_one hq).mpr (by linarith)) hl.ne')) hu
  unfold up
  rw [div_le_div_iff₀ hu hv]
  simp only [div_pow]
  field_simp
  have a : (n-x)^L ≤ (n-y)^L := by gcongr
  have b : n^L ≤ (n+1)^L := by gcongr; linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
end
end GP

namespace GP
noncomputable section

lemma down_bound {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) (h : w < n) (m : ℕ) :
    ((n:ℝ)*(n+2)/(n+1)^2)^(m+2) ≤ corr m n (-1) w*corr m n 1 w := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : (w:ℝ) < n := by exact_mod_cast h
  have ht := sub_pos.mpr (pow_lt_one₀ (show 0 ≤ (w:ℝ)/n by positivity)
    ((div_lt_one hp).mpr hh) (by omega : m+2 ≠ 0))
  unfold corr
  rw [div_mul_div_comm,le_div_iff₀ (by positivity),← sq]
  simpa only [sub_eq_add_neg] using low hn hw h (show 2 ≤ m+2 by omega)

lemma up_bound {n w : ℝ} (hn : 2 ≤ n) (hw : 1 ≤ w) (h : w ≤ n) (m : ℕ) :
    1-1/w^2 ≤ up (m+2) n (-1) w*up (m+2) n 1 w := by
  have hp : 0 < n := by linarith
  have ht := sub_pos.mpr (pow_lt_one₀ (div_nonneg (sub_nonneg.mpr h) hp.le)
    ((div_lt_one hp).mpr (by linarith)) (by omega : m+2 ≠ 0))
  unfold up
  rw [div_mul_div_comm,le_div_iff₀ (by positivity),← sq]
  simpa only [sub_eq_add_neg] using high hn hw h (m+1)
lemma below {n x y : ℕ} (hn : 2 ≤ n) (hx : x < n) (hy : y < n) (hs : n ≤ x+y)
    (m : ℕ) :
    2*((n:ℝ)^2/(n+1)^2)^(m+2) ≤
    ((x:ℝ)/(y+1))^(m+2)*(corr m n (-1) x*corr m n 1 y)+
    ((y:ℝ)/(x+1))^(m+2)*(corr m n (-1) y*corr m n 1 x) := by
  wlog h : y ≤ x generalizing x y
  · rw [add_comm (_ * (_ * _)) (_ * (_ * _))]
    exact this hy hx (by omega) (by omega)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (x:ℝ) ∈ Set.Ico (1:ℝ) n :=
    ⟨by exact_mod_cast (show 1 ≤ x by omega), by exact_mod_cast hx⟩
  have h₂ : (y:ℝ) ∈ Set.Ico (1:ℝ) n :=
    ⟨by exact_mod_cast (show 1 ≤ y by omega), by exact_mod_cast hy⟩
  have hxy : (y:ℝ) ≤ x := by exact_mod_cast h
  apply low_pair hn' hxy h₂.1 (by exact_mod_cast hs) _ _ _ _ _
    ((order_corr m hn').1 h₂ h₁ hxy) ((order_corr m hn').2 h₂ h₁ hxy)
    (down_bound hn (by omega) hx m) (down_bound hn (by omega) hy m)
  all_goals apply le_of_lt; apply corr_pos <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

lemma above {n x y : ℝ} (hn : 2 ≤ n) (hx : x ≤ n) (hy : y ≤ n) (hs : n+1 ≤ x+y)
    (m : ℕ) :
    2*(n^2/(n+1)^2)^(m+2) ≤
    (x/(y+1))^(m+2)*(up (m+2) n (-1) x*up (m+2) n 1 y)+
    (y/(x+1))^(m+2)*(up (m+2) n (-1) y*up (m+2) n 1 x) := by
  wlog h : y ≤ x generalizing x y
  · rw [add_comm (_ * (_ * _)) (_ * (_ * _))]
    exact this hy hx (by linarith) (by linarith)
  obtain ⟨hc,hd⟩ := up_order hn h (by linarith) hx (by omega : 0 < m+2)
  exact high_pair hn h (by linarith) hs m hc hd (up_bound hn (by linarith) hx m)
    (up_bound hn (by linarith) hy m)
end
end GP

namespace GP
noncomputable section

lemma choose_left {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    ((n-1).choose i:ℝ) = n.choose i * (((n:ℝ)-i)/n) := by
  have h := Nat.choose_mul_succ_eq (n-1) i
  rw [Nat.sub_add_cancel hn] at h
  have h' : ((n-1).choose i:ℝ) * n = n.choose i * ((n:ℝ)-i) := by
    exact_mod_cast (show ((n-1).choose i:ℝ) * n = n.choose i * ((n:ℝ)-i) by
      rw [← Nat.cast_sub hi]; exact_mod_cast h)
  rw [← mul_div_assoc,eq_div_iff (by positivity)]
  exact h'

lemma choose_right {n i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) :
    ((n-1).choose (i-1):ℝ) = n.choose i * ((i:ℝ)/n) := by
  have h := Nat.add_one_mul_choose_eq (n-1) (i-1)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hi] at h
  rw [← mul_div_assoc,eq_div_iff (by positivity)]
  rw [mul_comm]
  exact_mod_cast h

lemma decomp_diff {n i L : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) (a : ℝ) :
    diff n L a i = term n L a i * (1-(((n:ℝ)-i)/n)^L) := by
  unfold diff term
  rw [choose_left hn hi]
  simp only [mul_pow]
  ring

lemma dpos {n i L : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) (hu : i ≤ n) (hl : 1 ≤ L) :
    0 < 1-(((n:ℝ)-i)/n)^L := by
  have h : (i:ℝ) ≤ n := by exact_mod_cast hu
  have hp : 0 < (n:ℝ) := by positivity
  exact sub_pos.mpr (pow_lt_one₀ (div_nonneg (sub_nonneg.mpr h) hp.le)
    ((div_lt_one hp).mpr (sub_lt_self _ (by positivity))) (by omega))
end
end GP

namespace GP
noncomputable section
lemma prod0 {n i j : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) (hj : j ≤ n) (a : ℝ) (L : ℕ) :
    term (n-1) L a i * term (n+1) L a j =
      term n L a i * term n L a j * (((n:ℝ)+1)/n)^L *
        ((((n:ℝ)-i)/((n:ℝ)-j+1))^L) := by
  have hp : (0:ℝ) < n := by positivity
  have hz : (0:ℝ) < (n:ℝ)-j+1 := by
    have : (j:ℝ) ≤ n := by exact_mod_cast hj
    linarith
  have e := choose_left (n:=n+1) (i:=j) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at e
  push_cast at e
  unfold term
  rw [choose_left (by omega) hi,e]
  simp only [← mul_pow]
  congr 1
  field_simp
  ring

lemma prod1 {n i j : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (a : ℝ) (L : ℕ) :
    term (n-1) L a (i-1) * term (n+1) L a (j+1) =
      term n L a i * term n L a j * (((n:ℝ)+1)/n)^L *
        (((i:ℝ)/((j:ℝ)+1))^L) := by
  have hp : (0:ℝ) < n := by positivity
  have e := choose_right (n:=n+1) (i:=j+1) (by omega) (by omega)
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel] at e
  push_cast at e
  unfold term
  rw [choose_right (by omega) hi,e]
  simp only [← mul_pow]
  congr 1
  rw [pow_succ a j]
  conv_rhs => rw [show a^i=a^(i-1)*a by rw [← pow_succ,Nat.sub_add_cancel hi]]
  field_simp

lemma fuse {X Y A B U V W Z F H : ℝ}
    (h₁ : A*B = X*Y*F*H) (hu : U ≠ 0) (hv : V ≠ 0) :
    A*W*(B*Z) = (X*U*(Y*V))*F*(H*(W/U*(Z/V))) := by
  rw [mul_mul_mul_comm A W B Z,h₁]
  field_simp
end
end GP

namespace GP
noncomputable section
lemma branch0 {n i j : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hu : i < n) (hv : j < n) (a : ℝ) (m : ℕ) :
    diff (n-1) (m+2) a i * diff (n+1) (m+2) a j =
      diff n (m+2) a i * diff n (m+2) a j * (((n:ℝ)+1)/n)^(m+2) *
        ((((n-i:ℕ):ℝ)/(((n-j:ℕ):ℝ)+1))^(m+2) *
          (corr m n (-1) (n-i:ℕ)*corr m n 1 (n-j:ℕ))) := by
  rw [decomp_diff (by omega) (by omega),decomp_diff (by omega) (by omega),
    decomp_diff (by omega) hu.le,decomp_diff (by omega) hv.le]
  rw [fuse (prod0 hn hu.le hv.le a (m+2))
    (dpos (by omega) hi hu.le (by omega : 1 ≤ m+2)).ne'
    (dpos (by omega) hj hv.le (by omega : 1 ≤ m+2)).ne']
  unfold corr
  rw [Nat.cast_sub hu.le,Nat.cast_sub hv.le,Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  rw [show (n:ℝ)-1-i=n-i+ -1 by ring,show (n:ℝ)+1-j=n-j+1 by ring,sub_eq_add_neg (n:ℝ) 1]

lemma branch1 {n i j : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hu : i ≤ n) (hv : j ≤ n) (a : ℝ) (m : ℕ) :
    diff (n-1) (m+2) a (i-1) * diff (n+1) (m+2) a (j+1) =
      diff n (m+2) a i * diff n (m+2) a j * (((n:ℝ)+1)/n)^(m+2) *
        (((i:ℝ)/((j:ℝ)+1))^(m+2) *
          (up (m+2) n (-1) i*up (m+2) n 1 j)) := by
  rw [decomp_diff (by omega) (by omega),decomp_diff (by omega) (by omega),
    decomp_diff (by omega) hu,decomp_diff (by omega) hv]
  rw [fuse (prod1 hn hi a (m+2))
    (dpos (by omega) hi hu (by omega : 1 ≤ m+2)).ne'
    (dpos (by omega) hj hv (by omega : 1 ≤ m+2)).ne']
  unfold up
  rw [Nat.cast_sub hi,Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  rw [show (n:ℝ)-1-(i-1)=n-i by ring,show (n:ℝ)+1-(j+1)=n-j by ring,sub_eq_add_neg (n:ℝ) 1]
end
end GP

namespace GP
noncomputable section
open Finset

lemma rescale {n X Y P Q : ℝ} (hn : 0 < n) (hx : 0 ≤ X) (hy : 0 ≤ Y) (L : ℕ)
    (h : 2*(n^2/(n+1)^2)^L ≤ P+Q) :
    2*(n/(n+1))^L*(X*Y) ≤ X*Y*((n+1)/n)^L*P+Y*X*((n+1)/n)^L*Q := by
  rw [mul_comm Y X,← mul_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  apply le_of_eq
  have e : ((n+1)/n)^L*(n^2/(n+1)^2)^L = (n/(n+1))^L := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [← e]
  ring

lemma jump_bound {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ((n:ℝ)/(n+1))^(m+2)*(jump (m+2) a n)^2 ≤
      jump (m+2) a (n-1)*jump (m+2) a (n+1) := by
  apply bound hn (by omega) ha
  rintro ⟨i,j⟩ hp
  simp only [mem_product,mem_Icc] at hp
  obtain ⟨⟨hi,hu⟩,⟨hj,hv⟩⟩ := hp
  have hpos : 0 < (n:ℝ) := by positivity
  by_cases he : i+j ≤ n
  · simp only [shift,Prod.swap_prod_mk,he,show j+i ≤ n by omega,ite_true]
    rw [branch0 hn hi hj (by omega) (by omega),branch0 hn hj hi (by omega) (by omega)]
    exact rescale hpos (diff_nn _ _ ha _) (diff_nn _ _ ha _) _
      (below hn (by omega : n-i < n) (by omega : n-j < n) (by omega) m)
  simp only [shift,Prod.swap_prod_mk,he,show ¬j+i ≤ n by omega,ite_false]
  rw [branch1 hn hi hj hu hv,branch1 hn hj hi hv hu]
  exact rescale hpos (diff_nn _ _ ha _) (diff_nn _ _ ha _) _
    (above (by exact_mod_cast hn) (by exact_mod_cast hu) (by exact_mod_cast hv)
      (by exact_mod_cast (show n+1 ≤ i+j by omega)) m)
end
end GP

open Finset
namespace GP
noncomputable section
lemma row_one (n : ℕ) (a : ℝ) : row 1 a n = (a+1)^n := by
  unfold row term
  rw [add_pow]
  apply sum_congr rfl
  intro i _
  simp [mul_comm]

lemma jump_one (n : ℕ) (a : ℝ) : jump 1 a (n+1) = (a+1)^n*a := by
  simp only [jump,Nat.add_sub_cancel,row_one,pow_succ]
  ring

lemma linear {i : ℕ} (hi : 1 ≤ i) {a : ℝ} (_ha : 0 < a) :
    (((i:ℝ)+1)/(i+2))^1*(jump 1 a (i+1))^2 ≤ jump 1 a i*jump 1 a (i+2) := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  rw [pow_one]
  apply le_trans (mul_le_of_le_one_left (sq_nonneg _) (by rw [div_le_one (by positivity)]; linarith))
  rw [jump_one,jump_one,jump_one (k+1+1)]
  apply le_of_eq
  ring
end
end GP
