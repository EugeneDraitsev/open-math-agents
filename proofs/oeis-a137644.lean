import OMAStatements.S_oeis_a137644

-- Problem: oeis-a137644
-- Upstream: https://oeis.org/A137644
-- Credit: @EugeneDraitsev

/-!
A direct telescoping proof of R. J. Mathar's recurrence for Paul D. Hanna's
binomial sum. We work with zero-extended reciprocal factorials so the identity
of summands also holds at the moving endpoints. The certificate is polynomial.
-/

namespace A137644Rec

open Finset

-- Reciprocal factorials extended by zero remove all end-of-sum exceptions.
def f (z : ℤ) : ℚ := z.toNat.factorial
def r (z : ℤ) : ℚ := if z < 0 then 0 else (f z)⁻¹

lemma f_step (z : ℤ) (hz : 0 < z) : f z = z * f (z - 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, z = (m.succ : ℕ) := ⟨(z - 1).toNat, by omega⟩
  subst z
  simp [f, Nat.factorial_succ]

lemma r_zero {z : ℤ} (hz : z < 0) : r z = 0 := if_pos hz

lemma r_step (z : ℤ) : r (z - 1) = z * r z := by
  rcases lt_trichotomy z 0 with h|h|h
  · rw [r_zero h, r_zero (show z - 1 < 0 by omega), mul_zero]
  · subst z
    rw [r_zero (show (0 : ℤ) - 1 < 0 by decide)]
    simp
  · have nz : (z : ℚ) ≠ 0 := by positivity
    rw [r, r, if_neg (by omega), if_neg (by omega), f_step z h, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ nz, one_mul]

def fall (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | m + 1 => (x - m) * fall x m

lemma r_shift (z : ℤ) (i : ℕ) : r (z - i) = fall z i * r z := by
  induction i with
  | zero => simp [fall]
  | succ i ih =>
    rw [Nat.cast_succ, ← sub_sub, r_step, ih, fall, Int.cast_sub, Int.cast_natCast, mul_assoc]

lemma f_shift (z : ℤ) (i : ℕ) (hz : (i : ℤ) ≤ z) : f z = fall z i * f (z - i) := by
  induction i with
  | zero => simp [fall]
  | succ i ih =>
    have h := f_step (z - i) (by omega)
    rw [ih (by omega), h, Nat.cast_succ, ← sub_sub, fall, Int.cast_sub, Int.cast_natCast]
    ring

lemma binom (b a : ℕ) : (b.choose a : ℚ) = f b * r a * r ((b : ℤ) - a) := by
  by_cases h : a ≤ b
  · rw [Nat.cast_choose ℚ h, ← Nat.cast_sub h]
    rw [r, r, if_neg (by omega), if_neg (by omega)]
    simp [f, div_eq_mul_inv, mul_assoc, mul_comm]
  · rw [Nat.choose_eq_zero_of_lt (by omega), r_zero (show (b : ℤ) - a < 0 by omega)]
    simp

open OMA.S_oeis_a137644

def t (n k : ℤ) : ℚ :=
  f (n+k)^2 * r k * r n * r (n-k) * r (2*k)

-- A common summation interval for all five shifts.
lemma extend {m N : ℕ} (hm : m ≤ N) :
    (a m : ℚ) = ∑ k ∈ range (N+1), t m k := by
  calc
    (a m : ℚ) = ∑ k ∈ range (m+1), t m k := by
      unfold a
      push_cast
      apply sum_congr rfl
      intro k hk
      replace hk := mem_range.mp hk
      rw [binom, binom, Nat.cast_add, Nat.cast_sub (show k ≤ m by omega),
          show (m : ℤ) + k - k = m by ring, show (m : ℤ) + k - (m - k) = 2*k by ring, t]
      ring
    _ = _ := sum_subset (range_mono (by omega)) (by
      intro k _ h
      rw [mem_range] at h
      simp only [t, r_zero (show (m : ℤ) - k < 0 by omega), mul_zero, zero_mul])

def base (n k : ℤ) : ℚ :=
  f (n+k-4)^2 * r k * r n * r (n-k) * r (2*k)

def w (n k : ℚ) (i : ℕ) : ℚ :=
  fall n i * fall (n-k) i * (fall (n+k-i) (4-i))^2

lemma rescale (n k : ℤ) (hn : 4 ≤ n) (hk : 0 ≤ k) (i : ℕ) (hi : i ≤ 4) :
    t (n-i) k = w n k i * base n k := by
  unfold t w base
  rw [show n - i - k = n - k - i by ring, show n - i + k = n+k-i by ring,
      r_shift n i, r_shift (n-k) i, f_shift (n+k-i) (4-i) (by omega),
      show n + k - i - ((4-i : ℕ) : ℤ) = n+k-4 by omega]
  push_cast
  ring

def u (n k : ℚ) := (n+k-3)^2 * (n-k)
def v (k : ℚ) := k * (2*k) * (2*k-1)

lemma step (n k : ℤ) (hn : 4 ≤ n) (hk : 0 ≤ k) :
    u n k * base n k = v ((k : ℚ)+1) * base n (k+1) := by
  unfold base u v
  rw [show n+(k+1)-4 = n+k-3 by ring, f_step (n+k-3) (by omega),
      show n+k-3-1 = n+k-4 by ring,
      show n-(k+1) = n-k-1 by ring, r_step (n-k),
      show r k = ((k+1 : ℤ) : ℚ) * r (k+1) by simpa using r_step (k+1),
      show r (2*k) = fall (2*(k+1) : ℤ) 2 * r (2*(k+1)) by
        convert r_shift (2*(k+1)) 2 using 2
        norm_num
        ring]
  simp only [fall]
  push_cast
  ring

-- If B(k) = base n k, the certificate is v(k) p(n,k) B(k).
def p (n k : ℚ) : ℚ :=
  -n*(n-1) * (
    9*k^5 + (133*n - 129)*k^4
    + (534*n^2 - 1468*n + 693)*k^3
    + (982*n^3 - 4682*n^2 + 6215*n - 1791)*k^2
    + (881*n^4 - 6228*n^3 + 14731*n^2 - 12746*n + 2490)*k
    + (n-3)*(n-2)*(341*n^3 - 1628*n^2 + 2015*n - 540))

set_option maxHeartbeats 4000000 in
lemma polynomial (n k : ℚ) :
    45*n*(n-1)*w n k 0
    - 2*(157*n-66)*(n-1)*w n k 1
    + 12*(-3*n^2+21*n-26)*w n k 2
    - 2*(14*n+3)*(n-2)*w n k 3
    - 4*(2*n-5)*(n-3)*w n k 4 =
      u n k * p n (k+1) - v k * p n k := by
  norm_num [w, fall, p, u, v]
  ring

def cert (n k : ℤ) := v k * base n k * p n k

lemma localId (n k : ℤ) (hn : 4 ≤ n) (hk : 0 ≤ k) :
    45*(n : ℚ)*(n-1)*t n k
    - 2*(157*(n : ℚ)-66)*(n-1)*t (n-1) k
    + 12*(-3*(n : ℚ)^2+21*n-26)*t (n-2) k
    - 2*(14*(n : ℚ)+3)*(n-2)*t (n-3) k
    - 4*(2*(n : ℚ)-5)*(n-3)*t (n-4) k =
      cert n (k+1) - cert n k := by
  have H := rescale n k hn hk
  have e0 := H 0 (by decide)
  have e1 := H 1 (by decide)
  have e2 := H 2 (by decide)
  have e3 := H 3 (by decide)
  have e4 := H 4 (by decide)
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at e0 e1 e2 e3 e4
  unfold cert
  rw [e0, e1, e2, e3, e4, Int.cast_add, Int.cast_one, ← step n k hn hk]
  linear_combination base n k * polynomial n k

lemma boundary (n : ℕ) :
    (∑ k ∈ range (n+1), (cert n ((k : ℤ)+1) - cert n k)) = 0 := by
  let G (j : ℕ) := cert n j
  have H := sum_range_sub G (n+1)
  have he : G (n+1) = 0 := by
    have hr : r ((n : ℤ) - ↑(n+1 : ℕ)) = 0 := r_zero (by omega)
    simp only [G, cert, base, hr, mul_zero, zero_mul]
  have hs : G 0 = 0 := by simp [G, cert, v]
  rw [he, hs, sub_zero] at H
  simpa only [G, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using H

end A137644Rec

open A137644Rec OMA.S_oeis_a137644

theorem OMA.solution : type_of% @OMA.S_oeis_a137644.main := by
  intro n hn
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [extend (le_refl n), extend (Nat.sub_le n 1), extend (Nat.sub_le n 2),
      extend (Nat.sub_le n 3), extend (Nat.sub_le n 4)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) (boundary n)
  intro k _
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub hn]
  push_cast
  exact localId n k (by omega) (by omega)
