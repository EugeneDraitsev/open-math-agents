import OMAStatements.S_oeis_a137637

-- Problem: oeis-a137637
-- Upstream: https://oeis.org/A137637
-- Credit: @EugeneDraitsev

/-!
A direct telescoping proof of R. J. Mathar's recurrence for Paul D. Hanna's
binomial sum. We work with zero-extended reciprocal factorials so the identity
of summands also holds at the moving endpoints. The certificate is polynomial.
-/

namespace A137637Rec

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

open OMA.S_oeis_a137637

def t (n k : ℤ) : ℚ :=
  f (2*k+2)^2 * r k * r (k+2) * r (n-k) * r (3*k+2-n)

-- All shifts can be summed on one interval, including zeros at both ends.
lemma extend {m N : ℕ} (hm : m ≤ N) :
    (a m : ℚ) = ∑ k ∈ range (N+1), t m k := by
  calc
    (a m : ℚ) = ∑ k ∈ range (m+1), t m k := by
      unfold a
      push_cast
      apply sum_congr rfl
      intro k hk
      replace hk := mem_range.mp hk
      rw [binom, binom, Nat.cast_sub (show k ≤ m by omega)]
      push_cast
      rw [show 2*(k : ℤ)+2-k = k+2 by ring, show 2*(k : ℤ)+2-(m-k) = 3*k+2-m by ring, t]
      ring
    _ = _ := sum_subset (range_mono (by omega)) (by
      intro k _ h
      rw [mem_range] at h
      simp only [t, r_zero (show (m : ℤ) - k < 0 by omega), mul_zero, zero_mul])

def base (n k : ℤ) : ℚ :=
  f (2*k+2)^2 * r (k+1) * r (k+2) * r (n-k) * r (3*k+7-n)

def w (n k : ℚ) (i : ℕ) : ℚ :=
  (k+1) * fall (n-k) i * fall (3*k+7-n) (5-i)

lemma rescale (n k : ℤ) (i : ℕ) (hi : i ≤ 5) :
    t (n-i) k = w n k i * base n k := by
  unfold t w base
  rw [show n - i - k = n - k - i by ring,
      show 3*k+2-(n-i) = 3*k+7-n-((5-i : ℕ) : ℤ) by omega,
      r_shift (n-k) i, r_shift (3*k+7-n) (5-i),
      show r k = ((k+1 : ℤ) : ℚ) * r (k+1) by simpa using r_step (k+1)]
  push_cast
  ring

def u (n k : ℚ) := 4 * (k+2) * (2*k+3)^2 * (n-k)
def v (n k : ℚ) := (k+2) * fall (3*k+7-n) 3

lemma step (n k : ℤ) (hk : 0 ≤ k) :
    u n k * base n k = v n ((k : ℚ)+1) * base n (k+1) := by
  unfold base u v
  rw [show 2*(k+1)+2 = 2*k+4 by ring, f_shift (2*k+4) 2 (by omega),
      show 2*k+4-↑(2 : ℕ) = 2*k+2 by omega,
      show n-(k+1) = n-k-1 by ring, r_step (n-k),
      show 3*(k+1)+7-n = 3*k+10-n by ring,
      show r (3*k+7-n) = fall (3*k+10-n : ℤ) 3 * r (3*k+10-n) by
        simpa only [show 3*k+10-n-↑(3 : ℕ) = 3*k+7-n by omega] using r_shift (3*k+10-n) 3,
      show k+1+1 = k+2 by ring, show k+1+2 = k+3 by ring,
      show r (k+1) = ((k+2 : ℤ) : ℚ) * r (k+2) by
        simpa only [show k+2-1 = k+1 by ring] using r_step (k+2),
      show r (k+2) = ((k+3 : ℤ) : ℚ) * r (k+3) by
        simpa only [show k+3-1 = k+2 by ring] using r_step (k+3)]
  simp only [fall]
  push_cast
  ring

-- If B(k) = base n k, the certificate is v(n,k) p(n,k) B(k).
def p (n k : ℚ) : ℚ :=
  2*k^2*(140*n^2 + 517*n + 90) + 2*k*(6*n^3 + 86*n^2 + 697*n - 30)
    + 12*(n-4)*(n-3)*(n-2)

set_option maxHeartbeats 2000000 in
lemma polynomial (n k : ℚ) :
    -(n+2)*(73*n-24)*w n k 0
    + 2*(70*n^2+184*n+211)*w n k 1
    + (1113*n^2+126*n+604)*w n k 2
    + 4*(456*n^2-525*n+122)*w n k 3
    + 4*(310*n^2-696*n+291)*w n k 4
    + 2*(79*n-63)*(2*n-5)*w n k 5 =
      u n k * p n (k+1) - v n k * p n k := by
  norm_num [w, fall, p, u, v]
  ring

def cert (n k : ℤ) := v n k * base n k * p n k

lemma localId (n k : ℤ) (hk : 0 ≤ k) :
    -((n : ℚ)+2)*(73*n-24)*t n k
    + 2*(70*(n : ℚ)^2+184*n+211)*t (n-1) k
    + (1113*(n : ℚ)^2+126*n+604)*t (n-2) k
    + 4*(456*(n : ℚ)^2-525*n+122)*t (n-3) k
    + 4*(310*(n : ℚ)^2-696*n+291)*t (n-4) k
    + 2*(79*(n : ℚ)-63)*(2*n-5)*t (n-5) k =
      cert n (k+1) - cert n k := by
  have H := rescale n k
  have e0 := H 0 (by decide)
  have e1 := H 1 (by decide)
  have e2 := H 2 (by decide)
  have e3 := H 3 (by decide)
  have e4 := H 4 (by decide)
  have e5 := H 5 (by decide)
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at e0 e1 e2 e3 e4 e5
  unfold cert
  rw [e0, e1, e2, e3, e4, e5, Int.cast_add, Int.cast_one, ← step n k hk]
  linear_combination base n k * polynomial n k

lemma boundary (n : ℕ) (hn : 5 ≤ n) :
    (∑ k ∈ range (n+1), (cert n ((k : ℤ)+1) - cert n k)) = 0 := by
  let G (j : ℕ) := cert n j
  have H := sum_range_sub G (n+1)
  have he : G (n+1) = 0 := by
    have hr : r ((n : ℤ) - ↑(n+1 : ℕ)) = 0 := r_zero (by omega)
    simp only [G, cert, base, hr, mul_zero, zero_mul]
  have hs : G 0 = 0 := by
    -- At k = 0 the last three falling factors convert r(7-n) into r(4-n).
    have hr := r_shift (7-(n : ℤ)) 3
    rw [r_zero (show 7-(n : ℤ)-↑(3 : ℕ) < 0 by omega)] at hr
    push_cast at hr
    simp only [G, cert, v, base, Nat.cast_zero, Int.cast_zero, mul_zero, zero_add, sub_zero]
    linear_combination -(2 * f 2^2 * r 1 * r 2 * r n * p n 0) * hr
  rw [he, hs, sub_zero] at H
  simpa only [G, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using H

end A137637Rec

open A137637Rec OMA.S_oeis_a137637

theorem OMA.solution : type_of% @OMA.S_oeis_a137637.main := by
  intro n hn
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [extend (le_refl n), extend (Nat.sub_le n 1), extend (Nat.sub_le n 2),
      extend (Nat.sub_le n 3), extend (Nat.sub_le n 4), extend (Nat.sub_le n 5)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl ?_) (boundary n hn)
  intro k _
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega), Nat.cast_sub hn]
  push_cast
  exact localId n k (by omega)
