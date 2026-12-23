import OMAStatements.S_arxiv_2612_14686_conj_6_12
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

-- Problem: arxiv-2612-14686-conj-6-12
-- Upstream: https://arxiv.org/abs/2612.14686v1 (Section 6)
-- Credit: @EugeneDraitsev

/-!
Count odd positive solutions of ab + cd = N in two ways. If 4 divides N,
a quarter of them have ab ≡ 1 mod 4 and c > d. Swapping a and b on this
quarter relates its parity to the divisor convolution at odd indices.
A different quarter has a > c of opposite residues modulo 4. Subtraction
and halving carry it to the solutions for N/2 with b < 2d. The complementary
region has an involution with just one fixed point for powers of two.
The last step separates even indices in the original convolution.
-/

namespace DivisorQuarter

open Finset OMA.S_arxiv_2612_14686_conj_6_12

/-- If an involution exchanges the two parts of a partition, each has half
the size of the original set. -/
lemma halves {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (f : α → α) (maps : ∀ t ∈ s, f t ∈ s)
    (inv : ∀ t ∈ s, f (f t) = t) (flip : ∀ t ∈ s, p (f t) ↔ ¬ p t) :
    s.card = 2 * (s.filter p).card := by
  have he : (s.filter p).card = (s.filter (fun t => ¬ p t)).card := by
    refine card_bij' (fun t _ => f t) (fun u _ => f u) ?_ ?_ ?_ ?_
    · intro t h
      obtain ⟨ht, hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨maps t ht, fun hf => (flip t ht).mp hf hp⟩
    · intro t h
      obtain ⟨ht, hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨maps t ht, (flip t ht).mpr hp⟩
    · exact fun t h => inv t (mem_filter.mp h).1
    · exact fun t h => inv t (mem_filter.mp h).1
  have := card_filter_add_card_filter_not (s := s) p
  omega

lemma fixed_mod {α : Type} [Encodable α] [DecidableEq α] (s : Finset α)
    (f : α → α) (maps : ∀ t ∈ s, f t ∈ s) (inv : ∀ t ∈ s, f (f t) = t) :
    s.card % 2 = (s.filter (fun t => f t = t)).card % 2 := by
  let u := s.filter (fun t => ¬ f t = t)
  have he : u.card = 2 * (u.filter (fun t =>
      Encodable.encode t < Encodable.encode (f t))).card := by
    apply halves _ _ f
    · intro t h
      obtain ⟨ht, hn⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨maps t ht, by rw [inv t ht]; exact Ne.symm hn⟩
    · exact fun t h => inv t (mem_filter.mp h).1
    · intro t h
      obtain ⟨ht, hn⟩ := mem_filter.mp h
      rw [inv t ht]
      have hne : Encodable.encode (f t) ≠ Encodable.encode t :=
        fun e => hn (Encodable.encode_injective e)
      omega
  have hs : (s.filter (fun t => f t = t)).card + u.card = s.card :=
    card_filter_add_card_filter_not _
  omega

abbrev Quad := ℕ × ℕ × ℕ × ℕ
abbrev Tri := ℕ × ℕ × ℕ

def Q (N : ℕ) : Finset Quad :=
  let r := range (N+1)
  (r ×ˢ r ×ˢ r ×ˢ r).filter fun ⟨a,b,c,d⟩ =>
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 ∧ a*b+c*d = N

lemma memQ {N a b c d : ℕ} : (a,b,c,d) ∈ Q N ↔
    a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 ∧ a*b+c*d = N := by
  simp only [Q, mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
  intro h
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  have := Nat.le_mul_of_pos_right a (show 0 < b by omega)
  have := Nat.le_mul_of_pos_left b (show 0 < a by omega)
  have := Nat.le_mul_of_pos_right c (show 0 < d by omega)
  have := Nat.le_mul_of_pos_left d (show 0 < c by omega)
  omega

lemma residues {N a b c d : ℕ} (hN : N % 4 = 0) (h : (a,b,c,d) ∈ Q N) :
    (a+b+c+d) % 4 = 2 := by
  obtain ⟨ha,hb,hc,hd,rfl⟩ := memQ.mp h
  obtain ⟨u,rfl⟩ := Nat.odd_iff.mpr ha
  obtain ⟨v,rfl⟩ := Nat.odd_iff.mpr hb
  obtain ⟨x,rfl⟩ := Nat.odd_iff.mpr hc
  obtain ⟨y,rfl⟩ := Nat.odd_iff.mpr hd
  ring_nf at hN ⊢
  omega

def swapPairs : Quad → Quad := fun ⟨a,b,c,d⟩ => (c,d,a,b)
def swapLeft : Quad → Quad := fun ⟨a,b,c,d⟩ => (b,a,c,d)
def swapRight : Quad → Quad := fun ⟨a,b,c,d⟩ => (a,b,d,c)
def swapBoth : Quad → Quad := fun ⟨a,b,c,d⟩ => (b,a,d,c)

lemma pair_mem (N : ℕ) : ∀ q ∈ Q N, swapPairs q ∈ Q N := by
  rintro ⟨a,b,c,d⟩ ht
  obtain ⟨ha,hb,hc,hd,he⟩ := memQ.mp ht
  exact memQ.mpr ⟨hc,hd,ha,hb, by rw [Nat.add_comm,he]⟩

abbrev sameFirst (t : Quad) : Prop := t.1 % 4 = t.2.1 % 4
abbrev diffAcross (t : Quad) : Prop := t.1 % 4 ≠ t.2.2.1 % 4


lemma first_half (N : ℕ) (hN : N % 4 = 0) :
    (Q N).card = 2 * ((Q N).filter sameFirst).card := by
  refine halves _ _ swapPairs (pair_mem N) (fun _ _ => rfl) ?_
  rintro ⟨a,b,c,d⟩ ht
  have h := residues hN ht
  obtain ⟨ha,hb,hc,hd,_⟩ := memQ.mp ht
  change c % 4 = d % 4 ↔ ¬ a % 4 = b % 4
  omega

lemma other_half (N : ℕ) (hN : N % 4 = 0) :
    (Q N).card = 2 * ((Q N).filter diffAcross).card := by
  refine halves _ _ swapBoth ?_ (fun _ _ => rfl) ?_
  · rintro ⟨a,b,c,d⟩ ht
    obtain ⟨ha,hb,hc,hd,he⟩ := memQ.mp ht
    exact memQ.mpr ⟨hb,ha,hd,hc, by rw [Nat.mul_comm b, Nat.mul_comm d, he]⟩
  · rintro ⟨a,b,c,d⟩ ht
    have h := residues hN ht
    obtain ⟨ha,hb,hc,hd,_⟩ := memQ.mp ht
    change b % 4 ≠ d % 4 ↔ ¬ a % 4 ≠ c % 4
    omega

def X (N : ℕ) := ((Q N).filter sameFirst).filter fun t => t.2.2.1 > t.2.2.2
def Y (N : ℕ) := ((Q N).filter diffAcross).filter fun t => t.1 > t.2.2.1

lemma memX {N a b c d : ℕ} : (a,b,c,d) ∈ X N ↔
    (a,b,c,d) ∈ Q N ∧ a % 4 = b % 4 ∧ d < c := by
  simp only [X, mem_filter, sameFirst, and_assoc, gt_iff_lt]

lemma memY {N a b c d : ℕ} : (a,b,c,d) ∈ Y N ↔
    (a,b,c,d) ∈ Q N ∧ a % 4 ≠ c % 4 ∧ c < a := by
  simp only [Y, mem_filter, diffAcross, and_assoc, gt_iff_lt]

lemma first_quarter (N : ℕ) (hN : N % 4 = 0) : (Q N).card = 4 * (X N).card := by
  have hh : ((Q N).filter sameFirst).card = 2 * (X N).card := by
    refine halves _ _ swapRight ?_ (fun _ _ => rfl) ?_
    · rintro ⟨a,b,c,d⟩ h
      obtain ⟨ht,hp⟩ := mem_filter.mp h
      obtain ⟨ha,hb,hc,hd,he⟩ := memQ.mp ht
      exact mem_filter.mpr ⟨memQ.mpr ⟨ha,hb,hd,hc,by rw [Nat.mul_comm d, he]⟩,hp⟩
    · rintro ⟨a,b,c,d⟩ h
      obtain ⟨ht,hp⟩ := mem_filter.mp h
      have hsum := residues hN ht
      obtain ⟨ha,hb,hc,hd,_⟩ := memQ.mp ht
      change a % 4 = b % 4 at hp
      change c < d ↔ ¬ d < c
      omega
  have := first_half N hN
  omega

lemma second_quarter (N : ℕ) (hN : N % 4 = 0) : (Q N).card = 4 * (Y N).card := by
  have hh : ((Q N).filter diffAcross).card = 2 * (Y N).card := by
    refine halves _ _ swapPairs ?_ (fun _ _ => rfl) ?_
    · intro t h
      obtain ⟨ht,hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨pair_mem N _ ht,Ne.symm hp⟩
    · rintro ⟨a,b,c,d⟩ h
      obtain ⟨_,hp⟩ := mem_filter.mp h
      change a % 4 ≠ c % 4 at hp
      change a < c ↔ ¬ c < a
      omega
  have := other_half N hN
  omega

def diag (N : ℕ) := (X N).filter fun t => t.1 = t.2.1

lemma diag_mod (N : ℕ) : (X N).card % 2 = (diag N).card % 2 := by
  have he : (X N).filter (fun t => swapLeft t = t) = diag N := by
    ext ⟨a,b,c,d⟩
    simp [diag,swapLeft,eq_comm (a := b)]
  rw [← he]
  refine fixed_mod _ _ ?_ (fun _ _ => rfl)
  rintro ⟨a,b,c,d⟩ h
  obtain ⟨hq,hp,ho⟩ := memX.mp h
  obtain ⟨ha,hb,hc,hd,he⟩ := memQ.mp hq
  exact memX.mpr ⟨memQ.mpr ⟨hb,ha,hc,hd,by rw [Nat.mul_comm b, he]⟩,hp.symm,ho⟩

def low (M : ℕ) := (Q M).filter fun t => t.2.1 < 2*t.2.2.2
def high (M : ℕ) := (Q M).filter fun t => 2*t.2.2.2 < t.2.1

/-- Write a = c + 2u and b + d = 2v. Then ab + cd = 2(ub + cv). -/
lemma shrink (M : ℕ) (hm : M % 2 = 0) : (Y (2*M)).card = (low M).card := by
  refine card_bij' (fun ⟨a,b,c,d⟩ _ => ((a-c)/2,b,c,(b+d)/2))
    (fun ⟨u,b,c,v⟩ _ => (c+2*u,b,c,2*v-b)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b,c,d⟩ h
    obtain ⟨hq,hp,ho⟩ := memY.mp h
    obtain ⟨ha,hb,hc,hd,he⟩ := memQ.mp hq
    have hu : (a-c)/2 % 2 = 1 := by omega
    have hu' : c+2*((a-c)/2) = a := by omega
    have hv' : 2*((b+d)/2) = b+d := by omega
    have hprod : (a-c)/2*b + c*((b+d)/2) = M := by
      have e : 2*((a-c)/2*b + c*((b+d)/2)) = 2*M := by
        calc
          _ = (c + 2*((a-c)/2))*b + c*(2*((b+d)/2)) - c*b := by
            rw [show (c + 2*((a-c)/2))*b + c*(2*((b+d)/2)) =
              2*((a-c)/2*b + c*((b+d)/2)) + c*b by ring]
            omega
          _ = 2*M := by
            rw [hu',hv',mul_add]
            omega
      omega
    have hv : (b+d)/2 % 2 = 1 := by
      have hsum := residues (show 2*M % 4 = 0 by omega) hq
      omega
    exact mem_filter.mpr ⟨memQ.mpr ⟨hu,hb,hc,hv,hprod⟩,show b < 2*((b+d)/2) by omega⟩
  · rintro ⟨u,b,c,v⟩ h
    obtain ⟨hq,hl⟩ := mem_filter.mp h
    change b < 2*v at hl
    obtain ⟨hu,hb,hc,hv,he⟩ := memQ.mp hq
    refine memY.mpr ⟨memQ.mpr ⟨by omega,hb,hc,by omega,?_⟩,by omega,by omega⟩
    have eq : 2*v-b+b = 2*v := by omega
    calc
      _ = 2*(u*b) + c*(2*v-b+b) := by ring
      _ = 2*M := by rw [eq,← he]; ring
  · rintro ⟨a,b,c,d⟩ h
    obtain ⟨hq,hp,ho⟩ := memY.mp h
    obtain ⟨ha,hb,hc,hd,he⟩ := memQ.mp hq
    simp only [Prod.mk.injEq]
    exact ⟨by omega,trivial,trivial,by omega⟩
  · rintro ⟨u,b,c,v⟩ h
    have hl : b < 2*v := (mem_filter.mp h).2
    simp only [Prod.mk.injEq]
    exact ⟨by omega,trivial,trivial,by omega⟩

lemma partition_low (M : ℕ) : (Q M).card = (low M).card + (high M).card := by
  have he : high M = (Q M).filter (fun t => ¬ t.2.1 < 2*t.2.2.2) := by
    ext ⟨a,b,c,d⟩
    simp only [high, mem_filter, memQ]
    omega
  rw [he]
  exact (card_filter_add_card_filter_not _).symm

/-- On b > 2d this exchanges a with d and b-2d with c. -/
def reflectQ : Quad → Quad := fun ⟨a,b,c,d⟩ => (d,c+2*a,b-2*d,a)

lemma reflect_mem (M : ℕ) : ∀ t ∈ high M, reflectQ t ∈ high M := by
  rintro ⟨a,b,c,d⟩ h
  obtain ⟨hq,hb'⟩ := mem_filter.mp h
  change 2*d < b at hb'
  obtain ⟨ha,hb,hc,hd,he⟩ := memQ.mp hq
  refine mem_filter.mpr ⟨memQ.mpr ⟨hd,by omega,by omega,ha,?_⟩,show 2*a < c+2*a by omega⟩
  calc
    d*(c+2*a)+(b-2*d)*a = a*(b-2*d+2*d)+c*d := by ring
    _ = M := by rw [Nat.sub_add_cancel hb'.le, he]

lemma reflect_inv (M : ℕ) : ∀ t ∈ high M, reflectQ (reflectQ t) = t := by
  rintro ⟨a,b,c,d⟩ h
  have hb : 2*d < b := (mem_filter.mp h).2
  simp only [reflectQ, Nat.sub_add_cancel hb.le, Nat.add_sub_cancel]

lemma a_power (r : ℕ) : (2 : ℕ)^(r+2) % 4 = 0 := by
  rw [pow_add]
  norm_num

lemma high_odd (r : ℕ) : (high (2^(r+2))).card % 2 = 1 := by
  let M := (2 : ℕ)^(r+2)
  let m := (2 : ℕ)^(r+1)
  have he : M = 2*m := by unfold M m; rw [pow_succ _ (r+1),Nat.mul_comm]
  have hm : m % 2 = 0 := by unfold m; rw [pow_succ]; omega
  have hm' : 0 < m := by unfold m; positivity
  have hs : (high M).filter (fun t => reflectQ t = t) = {(1,m+1,m-1,1)} := by
    ext ⟨a,b,c,d⟩
    rw [mem_singleton]
    constructor
    · intro h
      obtain ⟨ht,hf⟩ := mem_filter.mp h
      obtain ⟨hq,hb'⟩ := mem_filter.mp ht
      obtain ⟨ha,hb,hc,hd,eq⟩ := memQ.mp hq
      simp only [reflectQ,Prod.mk.injEq] at hf
      obtain ⟨rfl,hb'',_,_⟩ := hf
      have ha1 : d = 1 := by
        have dvd : d ∣ M := ⟨b+c, by rw [← eq]; ring⟩
        have cop : d.Coprime M := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd)).pow_right _
        exact Nat.eq_one_of_dvd_one (cop.dvd_of_dvd_mul_left (by simpa using dvd : d ∣ M*1))
      subst d
      simp only [one_mul,mul_one] at eq
      simp only [Prod.mk.injEq]
      exact ⟨trivial,by omega,by omega,trivial⟩
    · rintro h
      rw [h]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨memQ.mpr ⟨rfl,by omega,by omega,rfl,?_⟩,
        show 2*1 < m+1 by omega⟩,?_⟩
      · simp only [one_mul,mul_one]; omega
      · simp only [reflectQ,Prod.mk.injEq]
        exact ⟨trivial,by omega,by omega,trivial⟩
  rw [fixed_mod _ _ (reflect_mem M) (reflect_inv M), hs,card_singleton]

lemma quarter_odd (n : ℕ) (hn : 2 ≤ n) : (X (2^n)).card % 2 = 1 := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, n = r+2 := ⟨n-2, by omega⟩
  have hN := a_power r
  have h1 := first_quarter _ hN
  have h2 := second_quarter _ hN
  have hm : (2 : ℕ)^(r+1) % 2 = 0 := by rw [pow_succ];omega
  have h3 := shrink _ hm
  rw [← pow_succ' _ (r+1)] at h3
  have h4 := partition_low (2^(r+1))
  have eqXY : (X (2^(r+2))).card = (Y (2^(r+2))).card := by omega
  rw [eqXY]
  change (Y (2^(r+2))).card = (low (2^(r+1))).card at h3
  rw [h3]
  cases r with
  | zero =>
    change (low 2).card % 2 = 1
    decide +kernel
  | succ k =>
    have h5 := first_half _ (a_power k)
    have h6 := high_odd k
    have hh : (low (2^(k+2))).card + (high (2^(k+2))).card =
        2 * ((Q (2^(k+2))).filter sameFirst).card := h4.symm.trans h5
    change (low (2^(k+2))).card % 2 = 1
    omega

/-- The factor-pair interpretation of the divisor sum. -/
def T (N : ℕ) : Finset Tri :=
  let r := range (N+1)
  (r ×ˢ r ×ˢ r).filter fun ⟨x,a,b⟩ => 0 < x ∧ 0 < a ∧ 0 < b ∧ x^2+a*b = N

lemma memT {N x a b : ℕ} : (x,a,b) ∈ T N ↔
    0 < x ∧ 0 < a ∧ 0 < b ∧ x^2+a*b = N := by
  simp only [T, mem_filter, mem_product, mem_range, and_iff_right_iff_imp]
  rintro ⟨hx,ha,hb,he⟩
  have := Nat.le_mul_of_pos_right a hb
  have := Nat.le_mul_of_pos_left b ha
  have := Nat.le_self_pow (by decide : 2 ≠ 0) x
  omega

def D (N : ℕ) := (T N).filter fun t => t.1 % 2 = 1
def L (N : ℕ) := (T N).filter fun t => t.2.1 % 2 = 1
def halfD (N : ℕ) := (D N).filter fun t => t.2.1 > t.2.2

lemma memD {N x a b : ℕ} (hN : N % 2 = 0) : (x,a,b) ∈ D N ↔
    x % 2 = 1 ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ x^2+a*b = N := by
  rw [D,mem_filter,memT]
  constructor
  · rintro ⟨⟨hx,ha,hb,he⟩,ho⟩
    change x % 2 = 1 at ho
    refine ⟨ho,?_,?_,he⟩
    all_goals
      have hh := congrArg (· % 2) he
      rw [sq,Nat.add_mod,Nat.mul_mod,Nat.mul_mod a,ho,hN] at hh
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one b with k|k <;> simp [h,k] at hh ⊢
  · rintro ⟨hx,ha,hb,he⟩
    exact ⟨⟨by omega,by omega,by omega,he⟩,hx⟩

lemma diag_iff {N x a b : ℕ} (hN : N % 2 = 0) :
    (x,x,a,b) ∈ diag N ↔ (x,a,b) ∈ halfD N := by
  simp only [diag, mem_filter,memX,memQ,halfD,memD hN, sq]
  tauto

lemma diag_card (N : ℕ) (hN : N % 2 = 0) : (diag N).card = (halfD N).card := by
  refine card_bij' (fun ⟨x,_,a,b⟩ _ => (x,a,b))
    (fun ⟨x,a,b⟩ _ => (x,x,a,b)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y,a,b⟩ h
    have e : x = y := (mem_filter.mp h).2
    subst y
    exact (diag_iff hN).mp h
  · rintro ⟨x,a,b⟩ h
    exact (diag_iff hN).mpr h
  · rintro ⟨x,y,a,b⟩ h
    have e : x = y := (mem_filter.mp h).2
    subst y
    rfl
  · exact fun _ _ => rfl

lemma twice_halfD (N : ℕ) (hN : N % 4 = 0) : (D N).card = 2 * (halfD N).card := by
  refine halves _ _ (fun ⟨x,a,b⟩ => (x,b,a)) ?_ (fun _ _ => rfl) ?_
  · rintro ⟨x,a,b⟩ h
    obtain ⟨ht,hx⟩ := mem_filter.mp h
    obtain ⟨hp,ha,hb,he⟩ := memT.mp ht
    exact mem_filter.mpr ⟨memT.mpr ⟨hp,hb,ha,by rw [Nat.mul_comm b, he]⟩,hx⟩
  · rintro ⟨x,a,b⟩ h
    obtain ⟨hx,ha,hb,he⟩ := (memD (by omega : N % 2 = 0)).mp h
    have hq : (x,x,a,b) ∈ Q N := memQ.mpr ⟨hx,hx,ha,hb,by simpa only [sq] using he⟩
    have := residues hN hq
    change a < b ↔ ¬ b < a
    omega

lemma odd_indices (n : ℕ) (hn : 2 ≤ n) : (D (2^n)).card % 4 = 2 := by
  have hN : (2 : ℕ)^n % 4 = 0 := by
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, n = r+2 := ⟨n-2, by omega⟩
    exact a_power r
  have h1 := quarter_odd n hn
  have h2 := diag_mod (2^n)
  have h3 := diag_card (2^n) (by omega)
  have h4 := twice_halfD _ hN
  omega

/- If x is even in x² + ab = 4N, either a and b are both even, or
exactly one is odd and the other is divisible by four. -/
def evenX (N : ℕ) := (T (4*N)).filter fun t => ¬ t.1 % 2 = 1
def oddA (N : ℕ) := (evenX N).filter fun t => t.2.1 % 2 = 1
def evenA (N : ℕ) := (evenX N).filter fun t => ¬ t.2.1 % 2 = 1
def oddB (N : ℕ) := (evenA N).filter fun t => t.2.2 % 2 = 1
def evenB (N : ℕ) := (evenA N).filter fun t => ¬ t.2.2 % 2 = 1

lemma four_dvd {x a b N : ℕ} (ht : (x,a,b) ∈ T (4*N))
    (hx : x % 2 ≠ 1) (ha : a % 2 = 1) : 4 ∣ b := by
  obtain ⟨_,_,_,he⟩ := memT.mp ht
  have he' : 4 ∣ a*b := by
    have ep : x = 2*(x/2) := by omega
    rw [ep, mul_pow] at he
    norm_num at he
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hc : a.Coprime 4 := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha)).pow_right 2
  exact hc.symm.dvd_of_dvd_mul_left he'

lemma swap_odd (N : ℕ) : (oddA N).card = (oddB N).card := by
  refine card_bij' (fun ⟨x,a,b⟩ _ => (x,b,a)) (fun ⟨x,b,a⟩ _ => (x,a,b)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨x,a,b⟩ h
    obtain ⟨he,ha⟩ := mem_filter.mp h
    obtain ⟨ht,hx⟩ := mem_filter.mp he
    have hd := four_dvd ht hx ha
    obtain ⟨xp,ap,bp,hprod⟩ := memT.mp ht
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨memT.mpr
      ⟨xp,bp,ap,by rw [Nat.mul_comm b, hprod]⟩,hx⟩,?_⟩,ha⟩
    change ¬ b % 2 = 1
    omega
  · rintro ⟨x,b,a⟩ h
    obtain ⟨he,ha⟩ := mem_filter.mp h
    obtain ⟨he',_⟩ := mem_filter.mp he
    obtain ⟨ht,hx⟩ := mem_filter.mp he'
    obtain ⟨xp,bp,ap,hprod⟩ := memT.mp ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨memT.mpr
      ⟨xp,ap,bp,by rw [Nat.mul_comm a, hprod]⟩,hx⟩,ha⟩

lemma shrink_odd (N : ℕ) : (oddA N).card = (L N).card := by
  refine card_bij' (fun ⟨x,a,b⟩ _ => (x/2,a,b/4))
    (fun ⟨x,a,b⟩ _ => (2*x,a,4*b)) ?_ ?_ ?_ ?_
  · rintro ⟨x,a,b⟩ h
    obtain ⟨he,ha⟩ := mem_filter.mp h
    obtain ⟨ht,hx⟩ := mem_filter.mp he
    have hd := four_dvd ht hx ha
    obtain ⟨xp,ap,bp,hprod⟩ := memT.mp ht
    change ¬ x % 2 = 1 at hx
    refine mem_filter.mpr ⟨memT.mpr ⟨by omega,ap,by omega,?_⟩,ha⟩
    have eq : 4*((x/2)^2+a*(b/4)) = 4*N := by
      calc
        _ = (2*(x/2))^2 + a*(4*(b/4)) := by ring
        _ = 4*N := by rw [show 2*(x/2) = x by omega, Nat.mul_div_cancel' hd,hprod]
    omega
  · rintro ⟨x,a,b⟩ h
    obtain ⟨ht,ha⟩ := mem_filter.mp h
    obtain ⟨xp,ap,bp,hprod⟩ := memT.mp ht
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨memT.mpr
      ⟨by omega,ap,by omega,by rw [← hprod]; ring⟩,?_⟩,ha⟩
    change ¬ (2*x) % 2 = 1
    omega
  · rintro ⟨x,a,b⟩ h
    obtain ⟨he,ha⟩ := mem_filter.mp h
    obtain ⟨ht,hx⟩ := mem_filter.mp he
    have hd := four_dvd ht hx ha
    change ¬ x % 2 = 1 at hx
    exact congrArg₂ (fun i j => (i,a,j)) (show 2*(x/2)=x by omega) (Nat.mul_div_cancel' hd)
  · rintro ⟨x,a,b⟩ _
    simp

lemma shrink_even (N : ℕ) : (evenB N).card = (T N).card := by
  refine card_bij' (fun ⟨x,a,b⟩ _ => (x/2,a/2,b/2))
    (fun ⟨x,a,b⟩ _ => (2*x,2*a,2*b)) ?_ ?_ ?_ ?_
  · rintro ⟨x,a,b⟩ h
    simp only [evenB,evenA,evenX,mem_filter,memT] at h ⊢
    obtain ⟨⟨⟨⟨xp,ap,bp,hprod⟩,hx⟩,ha⟩,hb⟩ := h
    refine ⟨by omega, by omega, by omega, ?_⟩
    have eq : 4*((x/2)^2+a/2*(b/2)) = 4*N := by
      calc
        _ = (2*(x/2))^2 + 2*(a/2)*(2*(b/2)) := by ring
        _ = 4*N := by rw [show 2*(x/2)=x by omega,show 2*(a/2)=a by omega,
          show 2*(b/2)=b by omega, hprod]
    omega
  · rintro ⟨x,a,b⟩ h
    obtain ⟨xp,ap,bp,hprod⟩ := memT.mp h
    simp only [evenB,evenA,evenX,mem_filter,memT]
    exact ⟨⟨⟨⟨by omega,by omega,by omega,by rw [← hprod]; ring⟩,by omega⟩,by omega⟩,by omega⟩
  · rintro ⟨x,a,b⟩ h
    simp only [evenB,evenA,evenX,mem_filter,memT] at h
    simp only [Prod.mk.injEq]
    exact ⟨by omega,by omega,by omega⟩
  · rintro ⟨x,a,b⟩ _
    simp

lemma recT (N : ℕ) :
    (T (4*N)).card = (D (4*N)).card + (T N).card + 2*(L N).card := by
  have h1 : (D (4*N)).card + (evenX N).card = (T (4*N)).card :=
    card_filter_add_card_filter_not _
  have h2 : (oddA N).card + (evenA N).card = (evenX N).card :=
    card_filter_add_card_filter_not _
  have h3 : (oddB N).card + (evenB N).card = (evenA N).card :=
    card_filter_add_card_filter_not _
  have := swap_odd N
  have := shrink_odd N
  have := shrink_even N
  omega

lemma recL (N : ℕ) : (L (4*N)).card = (D (4*N)).card + (L N).card := by
  have h : ((L (4*N)).filter fun t => t.1 % 2 = 1) = D (4*N) := by
    ext ⟨x,a,b⟩
    constructor
    · intro ht
      obtain ⟨hl,hx⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_filter.mp hl).1,hx⟩
    · intro ht
      have ha := ((memD (N := 4*N) (by omega)).mp ht).2.1
      obtain ⟨h0,hx⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h0,ha⟩,hx⟩
  have e : ((L (4*N)).filter fun t => ¬ t.1 % 2 = 1) = oddA N := by
    ext ⟨x,a,b⟩
    simp only [L,oddA,evenX,mem_filter]
    tauto
  rw [← shrink_odd N,← h,← e]
  exact (card_filter_add_card_filter_not _).symm

def idx (N : ℕ) := (range N).filter (fun k => 0 < k ∧ k ^ 2 < N)

lemma in_idx {N : ℕ} (t : Tri) (ht : t ∈ T N) : t.1 ∈ idx N := by
  obtain ⟨x,a,b⟩ := t
  obtain ⟨hx,ha,hb,he⟩ := memT.mp ht
  have := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have := Nat.mul_pos ha hb
  change x ∈ idx N
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hx,by omega⟩

lemma fiber_card (N k : ℕ) (hk : k ∈ idx N) :
    ((T N).filter (fun t => t.1 = k)).card = (N-k^2).divisors.card := by
  obtain ⟨hp,hl⟩ := (mem_filter.mp hk).2
  refine card_bij' (fun ⟨_,a,_⟩ _ => a) (fun d _ => (k,d,(N-k^2)/d)) ?_ ?_ ?_ ?_
  · rintro ⟨x,a,b⟩ h
    obtain ⟨ht,hx⟩ := mem_filter.mp h
    change x = k at hx
    subst x
    obtain ⟨_,_,_,he⟩ := memT.mp ht
    change a ∈ (N-k^2).divisors
    exact Nat.mem_divisors.mpr ⟨⟨b,by omega⟩,by omega⟩
  · intro d hd
    have e : d * ((N-k^2)/d) = N-k^2 := by
      rw [mul_comm, Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]
    have hpos : 0 < d * ((N-k^2)/d) := by omega
    have ha := Nat.pos_of_mul_pos_left hpos
    have hb := Nat.pos_of_mul_pos_right hpos
    exact mem_filter.mpr ⟨memT.mpr ⟨hp,hb,ha,by omega⟩,rfl⟩
  · rintro ⟨x,a,b⟩ h
    obtain ⟨ht,hx⟩ := mem_filter.mp h
    change x = k at hx
    subst x
    obtain ⟨_,ha,_,he⟩ := memT.mp ht
    change (k,a,(N-k^2)/a) = (k,a,b)
    rw [show N-k^2 = a*b by omega, Nat.mul_div_cancel_left _ ha]
  · exact fun _ _ => rfl

lemma countT (N : ℕ) :
    (T N).card = ∑ k ∈ idx N, (N-k^2).divisors.card := by
  rw [card_eq_sum_card_fiberwise (s := T N) (t := idx N) (f := Prod.fst)
    (fun t ht => in_idx t ht)]
  exact sum_congr rfl fun k hk => fiber_card N k hk

lemma countD (N : ℕ) :
    (D N).card = ∑ k ∈ (idx N).filter (fun k => k % 2 = 1), (N-k^2).divisors.card := by
  have hm : Set.MapsTo Prod.fst (D N : Set Tri)
      (↑((idx N).filter fun k => k % 2 = 1) : Set ℕ) := by
    intro t ht
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨in_idx t h,h'⟩
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hi,ho⟩ := mem_filter.mp hk
  refine Eq.trans ?_ (fiber_card N k hi)
  congr 1
  ext t
  simp only [D,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,by rw [h.2];exact ho⟩,h.2⟩

lemma coeff_eq (N : ℕ) : coeff N = ((T N).card : ℤ) - 2 * ((D N).card : ℤ) := by
  rw [countT,countD,sum_filter (fun k : ℕ => k % 2 = 1),Nat.cast_sum,Nat.cast_sum,
    mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp [(Nat.even_iff.mpr h).neg_one_pow,h]
  · simp [(Nat.odd_iff.mpr h).neg_one_pow,h]
    ring

lemma residuesTL : ∀ n : ℕ,
    (T (2^n)).card % 4 = (if n % 4 = 0 then 0 else if n % 4 = 2 then 2 else 1) ∧
    (L (2^n)).card % 2 = n % 2
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | n+2 => by
    have hT := recT (2^n)
    have hL := recL (2^n)
    have hD := odd_indices (n+2) (by omega)
    rw [show (2 : ℕ)^(n+2) = 4*2^n by rw [pow_add];ring] at hD ⊢
    obtain ⟨ih,jh⟩ := residuesTL n
    split_ifs at ih ⊢ <;> omega
end DivisorQuarter

open DivisorQuarter

theorem OMA.solution : type_of% @OMA.S_arxiv_2612_14686_conj_6_12.main := by
  intro n hn
  rw [coeff_eq]
  have hD := odd_indices n hn
  have ht := (residuesTL n).1
  split_ifs at ht ⊢ <;> omega
