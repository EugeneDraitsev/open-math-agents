import OMAStatements.S_smallest_polyomino_with_all_colour_contacts
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

-- Problem: smallest-polyomino-with-all-colour-contacts
-- Upstream: https://oeis.org/A278299
-- Credit: @EugeneDraitsev

open OMA.S_smallest_polyomino_with_all_colour_contacts
namespace PolyContacts
open Finset

/- If we head right, at least one cell per row has no successor.
   The same argument applies to the upward direction. -/
private lemma edge_count (P : Finset Cell) (step : Cell → Cell)
    (line pos : Cell → ℤ)
    (hs : ∀ p, line (step p) = line p)
    (hp : ∀ p, pos p < pos (step p)) :
    (P.filter fun p => step p ∈ P).card + (P.image line).card ≤ P.card := by
  have sub : P.image line ⊆ (P.filter fun p => step p ∉ P).image line := by
    intro l hl
    obtain ⟨p, hmem, rfl⟩ := mem_image.mp hl
    obtain ⟨u, hu, hmax⟩ := exists_max_image (P.filter fun u => line u = line p)
      pos ⟨p, mem_filter.mpr ⟨hmem, rfl⟩⟩
    obtain ⟨hi, he⟩ := mem_filter.mp hu
    refine mem_image.mpr ⟨u, mem_filter.mpr ⟨hi, ?_⟩, he⟩
    intro ht
    exact (not_le_of_gt (hp u)) (hmax _ (mem_filter.mpr ⟨ht, (hs u).trans he⟩))
  exact (Nat.add_le_add_left ((card_le_card sub).trans card_image_le) _).trans_eq
    (card_filter_add_card_filter_not (s := P) (fun p => step p ∈ P))

private def label (c : Cell → Fin 23) (p q : Cell) :=
  (min (c p) (c q), max (c p) (c q))

private lemma label_comm (c : Cell → Fin 23) (p q : Cell) :
    label c p q = label c q p := by simp only [label, min_comm, max_comm]

private lemma lower (P : Finset Cell) (c : Cell → Fin 23) (h : Realizes P c) :
    139 ≤ P.card := by
  let R : Cell → Cell := fun p => (p.1 + 1, p.2)
  let U : Cell → Cell := fun p => (p.1, p.2 + 1)
  let H := P.filter (fun p => R p ∈ P)
  let V := P.filter (fun p => U p ∈ P)
  let A := H.image (fun p => label c p (R p))
  let B := V.image (fun p => label c p (U p))
  have edge : ∀ p ∈ P, ∀ q ∈ P, Forward p q → label c p q ∈ A ∪ B := by
    intro p hp q hq hdir
    rcases hdir with rfl | rfl
    · exact mem_union_left _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp,hq⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp,hq⟩, rfl⟩)
  let pairs := univ.filter (fun t : Fin 23 × Fin 23 => t.1 < t.2)
  have hc : pairs.card = 253 := by unfold pairs; decide +kernel
  have sub : pairs ⊆ A ∪ B := by
    rintro ⟨i,j⟩ hij
    have hij' : i < j := (mem_filter.mp hij).2
    obtain ⟨p, hp, q, hq, hadj, rfl, rfl⟩ := h i j hij'
    have hh : label c p q ∈ A ∪ B := by
      rcases hadj with e | e
      · exact edge p hp q hq e
      · rw [label_comm]
        exact edge q hq p hp e
    simpa only [label, min_eq_left hij'.le, max_eq_right hij'.le] using hh
  have hb : 253 ≤ H.card + V.card := calc
    _ = pairs.card := hc.symm
    _ ≤ (A ∪ B).card := card_le_card sub
    _ ≤ A.card + B.card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add card_image_le card_image_le
  let X := P.image Prod.fst
  let Y := P.image Prod.snd
  have hh : H.card + Y.card ≤ P.card :=
    edge_count P R Prod.snd Prod.fst (fun _ => rfl) (fun p => by simp [R])
  have hv : V.card + X.card ≤ P.card :=
    edge_count P U Prod.fst Prod.snd (fun _ => rfl) (fun p => by simp [U])
  have rect : P.card ≤ X.card * Y.card := calc
    _ ≤ (X ×ˢ Y).card := card_le_card (by
      intro p hp
      exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩)
    _ = _ := card_product _ _
  by_contra! hsmall
  have hs : X.card + Y.card ≤ 23 := by omega
  have ha := Nat.mul_le_mul_right (X.card + Y.card) hs
  have hb' : 4 * (X.card * Y.card) ≤ (X.card + Y.card) * (X.card + Y.card) := by
    nlinarith [sq_nonneg ((X.card : ℤ) - Y.card)]
  omega

/- The top three rows omit five corner cells. In the rest of the board,
   reflection in the vertical axis exchanges colors 2k and 2k+1 and
   preserves 22. We check the resulting array directly. -/
private def rows : List (List ℕ) := [
  [23, 14, 12, 22, 18,  4,  5, 19, 22, 13, 15, 23],
  [23, 10,  6, 11,  8,  0,  1,  9, 10,  7, 11, 23],
  [22,  0, 16,  4,  2, 15, 14,  3,  5, 17,  1, 23],
  [ 1, 13, 19,  6,  0, 20, 21,  1,  7, 18, 12,  0],
  [ 6, 17,  0,  3, 18, 16, 17, 19,  2,  1, 16,  7],
  [20, 12, 21, 16, 15,  9,  8, 14, 17, 20, 13, 21],
  [19,  4, 10,  8,  5, 20, 21,  4,  9, 11,  5, 18],
  [11,  3, 15,  6, 14, 18, 19, 15,  7, 14,  2, 10],
  [16, 10, 12,  5,  0, 11, 10,  1,  4, 13, 11, 17],
  [22, 20,  3, 21,  9, 12, 13,  8, 20,  2, 21, 22],
  [ 9, 14, 22,  6, 18,  2,  3, 19,  7, 22, 15,  8],
  [ 2, 16,  5,  9, 13,  6,  7, 12,  8,  4, 17,  3]]

private def raw (p : Cell) :=
  ((rows[p.1.toNat]?).getD [])[p.2.toNat]?.getD 23

private def paint (p : Cell) : Fin 23 :=
  ⟨raw p % 23, Nat.mod_lt _ (by decide)⟩

private def board : Finset Cell :=
  (((range 12) ×ˢ (range 12)).image (fun t => ((t.1 : ℤ), (t.2 : ℤ)))).filter
    (fun p => raw p < 23)

private lemma board_card : board.card = 139 := by decide +kernel

/-- Move down to row 11, then left to the origin of that row. -/
private def nextCell (p : Cell) : Cell :=
  if p.1 < 11 then (p.1 + 1, p.2) else (p.1, p.2 - 1)

private def dist (p : Cell) := (11 - p.1 + p.2).toNat

private lemma closer : ∀ p ∈ board, p ≠ (11,0) →
    nextCell p ∈ board ∧ dist (nextCell p) < dist p ∧
    (nextCell p = (p.1 + 1, p.2) ∨ p = ((nextCell p).1, (nextCell p).2 + 1)) := by
  decide +kernel

private def Link (p q : Cell) : Prop := p ∈ board ∧ q ∈ board ∧ Adj p q

private lemma paths (u : Cell) (hu : u ∈ board) :
    Relation.ReflTransGen Link u (11,0) ∧ Relation.ReflTransGen Link (11,0) u := by
  by_cases h : u = (11,0)
  · subst u
    exact ⟨.refl, .refl⟩
  have ⟨hv, hlt, hstep⟩ := closer u hu h
  have e : Adj u (nextCell u) := hstep.imp Or.inl Or.inr
  have ⟨h₁,h₂⟩ := paths _ hv
  exact ⟨h₁.head ⟨hu, hv, e⟩, h₂.tail ⟨hv, hu, e.symm⟩⟩
termination_by dist u

private lemma connected : Connected board := by
  refine ⟨⟨(11,0), by decide +kernel⟩, fun u hu v hv => ?_⟩
  exact (paths u hu).1.trans (paths v hv).2

private lemma all_pairs : ∀ i j : Fin 23, i < j →
    ∃ p ∈ board, paint p = i ∧
      (((p.1 + 1, p.2) ∈ board ∧ paint (p.1 + 1, p.2) = j) ∨
       ((p.1, p.2 + 1) ∈ board ∧ paint (p.1, p.2 + 1) = j) ∨
       ((p.1 - 1, p.2) ∈ board ∧ paint (p.1 - 1, p.2) = j) ∨
       ((p.1, p.2 - 1) ∈ board ∧ paint (p.1, p.2 - 1) = j)) := by
  decide +kernel

private lemma colors : Realizes board paint := by
  intro i j hij
  obtain ⟨p,hp,hi,h⟩ := all_pairs i j hij
  refine ⟨p,hp,?_⟩
  rcases h with ⟨he,hc⟩ | ⟨he,hc⟩ | ⟨he,hc⟩ | ⟨he,hc⟩
  · exact ⟨_,he,.inl (.inl rfl),hi,hc⟩
  · exact ⟨_,he,.inl (.inr rfl),hi,hc⟩
  · exact ⟨_,he,.inr (.inl (by simp)),hi,hc⟩
  · exact ⟨_,he,.inr (.inr (by simp)),hi,hc⟩

end PolyContacts

open PolyContacts

theorem OMA.solution : type_of% @OMA.S_smallest_polyomino_with_all_colour_contacts.main := by
  exact ⟨⟨board, paint, board_card, connected, colors⟩, fun P c _ h => lower P c h⟩
