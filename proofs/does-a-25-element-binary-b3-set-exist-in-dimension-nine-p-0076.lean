import OMAStatements.S_does_a_25_element_binary_b3_set_exist_in_dimension_nine_p_0076
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

-- Problem: P-0076, a binary B₃ set of 25 words of length nine
-- Upstream: https://github.com/mikec-ai/math-research/tree/0e0be6baadc0ee81b1d525f7eae385838140c234/binary-b3
-- Credit: @EugeneDraitsev

/-!
The witness was obtained by simulated annealing restricted to sets with
distinct pair sums. The search is independent of this proof. Encode each
word in base four. The kernel checks that all 2925 sums of three codes
with nondecreasing indices are distinct, using one bit for each sum.
-/

namespace TwentyFive

-- Binary words interpreted as numbers in base four, least significant
-- coordinate first. The table is indexed by the integers from 0 to 24.
def code (i : ℕ) : ℕ :=
  (if i < 12 then
    (if i < 6 then
      (if i < 3 then
        (if i < 1 then 64 else (if i < 2 then 85 else 260))
        else
        (if i < 4 then 1045 else (if i < 5 then 4101 else 4112)))
      else
      (if i < 9 then
        (if i < 7 then 16657 else (if i < 8 then 17748 else 21524))
        else
        (if i < 10 then 21569 else (if i < 11 then 21761 else 21824))))
    else
    (if i < 18 then
      (if i < 15 then
        (if i < 13 then 65536 else (if i < 14 then 66625 else 66640))
        else
        (if i < 16 then 66816 else (if i < 17 then 69712 else 69969)))
      else
      (if i < 21 then
        (if i < 19 then 70933 else (if i < 20 then 70980 else 82193))
        else
        (if i < 23 then (if i < 22 then 82945 else 82964) else (if i < 24 then 86085 else 87044)))))

def triples : List (ℕ × ℕ × ℕ) :=
  (List.range 25).flatMap fun c =>
    (List.range (c+1)).flatMap fun b =>
      (List.range (b+1)).map fun a => (a,b,c)

def value (t : ℕ × ℕ × ℕ) : ℕ :=
  code t.1 + code t.2.1 + code t.2.2

def fresh : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, mask => !mask.testBit k && fresh ks (mask ||| (1 <<< k))

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 35000 in
theorem checked : fresh (triples.map value) 0 = true := by
  decide +kernel

lemma fresh_sound (xs : List ℕ) (s : ℕ) (ok : fresh xs s = true) :
    xs.Nodup ∧ ∀ x ∈ xs, s.testBit x = false := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    rw [fresh, Bool.and_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨hn, hm⟩ := ih _ ok.2
    constructor
    · refine List.nodup_cons.mpr ⟨?_, hn⟩
      intro ha
      have h := hm a ha
      simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at h
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact ok.1
      · have ht := hm x h
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at ht
        exact ht.1

def word (i : Fin 25) (j : Fin 9) : Fin 2 :=
  ⟨(code i.val / 4 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩

lemma packed (i : Fin 25) :
    code i.val = ∑ j : Fin 9, (word i j).val * 4 ^ j.val := by
  fin_cases i <;> decide +kernel

lemma pack_sum (a b c d e f : Fin 25)
    (h : ∀ j : Fin 9, ((word a j).val : ℤ) + (word b j).val + (word c j).val =
        ((word d j).val : ℤ) + (word e j).val + (word f j).val) :
    code a.val + code b.val + code c.val = code d.val + code e.val + code f.val := by
  rw [packed a, packed b, packed c, packed d, packed e, packed f,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← Nat.add_mul]
  have := h j
  congr 1
  omega

lemma appears (x y z : Fin 25) (h : x ≤ y) (k : y ≤ z) :
    (x.val, y.val, z.val) ∈ triples := by
  exact List.mem_flatMap.mpr ⟨z.val, List.mem_range.mpr z.isLt,
    List.mem_flatMap.mpr ⟨y.val, List.mem_range.mpr (Nat.lt_succ_of_le k),
      List.mem_map.mpr ⟨x.val, List.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩⟩⟩

lemma unique_sorted (a b c d e f : Fin 25) (ab : a ≤ b) (bc : b ≤ c)
    (de : d ≤ e) (ef : e ≤ f)
    (h : code a.val + code b.val + code c.val = code d.val + code e.val + code f.val) :
    a = d ∧ b = e ∧ c = f := by
  have hn := (fresh_sound _ _ checked).1
  have eq := List.inj_on_of_nodup_map hn (appears _ _ _ ab bc) (appears _ _ _ de ef) h
  simp only [Prod.mk.injEq] at eq
  exact ⟨Fin.ext eq.1, Fin.ext eq.2.1, Fin.ext eq.2.2⟩

lemma arrange (a b c : Fin 25) :
    ∃ x y z : Fin 25, x ≤ y ∧ y ≤ z ∧ [a, b, c].Perm [x, y, z] ∧
      code a.val + code b.val + code c.val = code x.val + code y.val + code z.val := by
  rcases le_total a b with ab | ba
  · rcases le_total b c with bc | cb
    · exact ⟨a, b, c, ab, bc, .refl _, rfl⟩
    rcases le_total a c with ac | ca
    · exact ⟨a, c, b, ac, cb, .cons _ (.swap _ _ _), by omega⟩
    · exact ⟨c, a, b, ca, ab, .trans (.cons _ (.swap _ _ _)) (.swap _ _ _), by omega⟩
  · rcases le_total a c with ac | ca
    · exact ⟨b, a, c, ba, ac, .swap _ _ _, by omega⟩
    rcases le_total b c with bc | cb
    · exact ⟨b, c, a, bc, ca, .trans (.swap _ _ _) (.cons _ (.swap _ _ _)), by omega⟩
    · exact ⟨c, b, a, cb, ba, .trans (.swap _ _ _)
        (.trans (.cons _ (.swap _ _ _)) (.swap _ _ _)), by omega⟩

lemma distinct : Function.Injective word := by
  intro i j hij
  have h : code i.val = code j.val := by rw [packed i, packed j, hij]
  exact (unique_sorted i i i j j j le_rfl le_rfl le_rfl le_rfl (by rw [h])).1

lemma identify (a b c d e f : Fin 25)
    (h : code a.val + code b.val + code c.val = code d.val + code e.val + code f.val) :
    [a, b, c].Perm [d, e, f] := by
  obtain ⟨x,y,z,xy,yz,p,hp⟩ := arrange a b c
  obtain ⟨u,v,w,uv,vw,q,hq⟩ := arrange d e f
  obtain ⟨rfl,rfl,rfl⟩ := unique_sorted x y z u v w xy yz uv vw (hp.symm.trans (h.trans hq))
  exact p.trans q.symm

end TwentyFive

open TwentyFive

theorem OMA.solution : type_of% @OMA.S_does_a_25_element_binary_b3_set_exist_in_dimension_nine_p_0076.main := by
  refine ⟨word, distinct, ?_⟩
  intro a b c d e f h
  exact identify a b c d e f (pack_sum a b c d e f h)
