import Stars

open Finset
namespace OreSeveralStars

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

def largeVertices : Finset V := univ.filter (fun v => 1 < G.degree v)

omit [DecidableEq V] in
theorem excess_bound : Stars.excess G ≤ (largeVertices G).card * (G.maxDegree - 1) := by
  unfold Stars.excess
  have eq : (∑ v : V, (G.degree v - 1)) =
      ∑ v ∈ largeVertices G, (G.degree v - 1) := by
    unfold largeVertices
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases h : 1 < G.degree v
    · simp [h]
    · simp [h, Nat.sub_eq_zero_of_le (by omega : G.degree v ≤ 1)]
  rw [eq]
  calc
    _ ≤ ∑ _v ∈ largeVertices G, (G.maxDegree - 1) := by
      apply sum_le_sum
      intro v _
      exact Nat.sub_le_sub_right (G.degree_le_maxDegree v) _
    _ = _ := by simp

omit [DecidableEq V] in
theorem ore_price [Nonempty V] : 2 + (G.maxDegree - 1) ≤ gardenOreDegree G := by
  classical
  by_cases h : 0 < G.maxDegree
  · obtain ⟨v,hv⟩ := G.exists_maximal_degree_vertex
    have positive : 0 < G.degree v := hv.symm ▸ h
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (by simpa using positive :
      0 < (G.neighborFinset v).card)
    have edge : G.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
    have low : 0 < G.degree w := (G.degree_pos_iff_exists_adj w).mpr ⟨v,edge.symm⟩
    have upper := ore_edge_bound G edge
    omega
  · have zero : G.maxDegree = 0 := by omega
    rw [zero]
    unfold gardenOreDegree
    omega

theorem severalStars [Nonempty V]
    (forest : ∀ u v, G.Adj u v → G.degree u ≤ 1 ∨ G.degree v ≤ 1)
    (few : 2 * (largeVertices G).card ≤ gardenOreDegree H)
    (strict : gardenOreDegree G * gardenOreDegree H < 2 * Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬ H.Adj (f u) (f v) := by
  apply Stars.forest G H forest
  have e := excess_bound G
  have upper := Nat.mul_le_mul_right (gardenOreDegree H) (ore_price G)
  have count := Nat.mul_le_mul_right (G.maxDegree - 1) few
  rw [Nat.add_mul] at upper
  have doubled := Nat.mul_le_mul_left 2 e
  rw [Nat.mul_assoc] at count
  rw [mul_comm (gardenOreDegree H)] at count
  omega


theorem center_cost
    (forest : ∀ u v, G.Adj u v → G.degree u ≤ 1 ∨ G.degree v ≤ 1) :
    Stars.excess G + 2 * (largeVertices G).card ≤ Fintype.card V := by
  let A := largeVertices G
  have large (x : V) : x ∈ A ↔ 1 < G.degree x := by simp [A,largeVertices]
  have low {x y : V} (hx : x ∈ A) (edge : G.Adj x y) : G.degree y ≤ 1 :=
    (forest x y edge).resolve_left (by have := (large x).mp hx; omega)
  have separate : (↑A : Set V).PairwiseDisjoint (fun x => G.neighborFinset x) := by
    intro x hx y hy distinct
    apply Finset.disjoint_left.mpr
    intro z a b
    have hx' : x ∈ G.neighborFinset z :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp a).symm
    have hy' : y ∈ G.neighborFinset z :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp b).symm
    have two : 2 ≤ (G.neighborFinset z).card := by
      have hs : ({x,y} : Finset V) ⊆ G.neighborFinset z := by
        simp [insert_subset_iff,hx',hy']
      simpa [distinct] using card_le_card hs
    rw [SimpleGraph.card_neighborFinset_eq_degree] at two
    have := low hx ((SimpleGraph.mem_neighborFinset _ _ _).mp a)
    omega
  let B := A.biUnion (fun x => G.neighborFinset x)
  have disjoint : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz he
    obtain ⟨x,hx,edge⟩ := mem_biUnion.mp he
    have h := low hx ((SimpleGraph.mem_neighborFinset _ _ _).mp edge)
    have hz' := (large z).mp hz
    omega
  have total := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint disjoint] at total
  have cover : B.card = ∑ x ∈ A, G.degree x := by
    simp [B,card_biUnion separate,SimpleGraph.card_neighborFinset_eq_degree]
  have excess : Stars.excess G = ∑ x ∈ A, (G.degree x - 1) := by
    unfold Stars.excess A largeVertices
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : 1 < G.degree x
    · simp [h]
    · simp [h, Nat.sub_eq_zero_of_le (by omega : G.degree x ≤ 1)]
  have degreeSum : (∑ x ∈ A, G.degree x) = Stars.excess G + A.card := by
    rw [excess,card_eq_sum_ones,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have := (large x).mp hx
    omega
  rw [cover,degreeSum] at total
  change Stars.excess G + 2*A.card ≤ Fintype.card V
  omega

theorem anyStarForest [Nonempty V]
    (forest : ∀ u v, G.Adj u v → G.degree u ≤ 1 ∨ G.degree v ≤ 1)
    (strict : gardenOreDegree G * gardenOreDegree H < 2 * Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬ H.Adj (f u) (f v) := by
  by_cases few : 2 * (largeVertices G).card ≤ gardenOreDegree H
  · exact severalStars G H forest few strict
  · apply Stars.forest G H forest
    have bound := center_cost G forest
    omega

theorem eitherStarForest [Nonempty V]
    (shape : (∀ u v, G.Adj u v → G.degree u ≤ 1 ∨ G.degree v ≤ 1) ∨
      (∀ u v, H.Adj u v → H.degree u ≤ 1 ∨ H.degree v ≤ 1))
    (strict : gardenOreDegree G * gardenOreDegree H < 2 * Fintype.card V) :
    ∃ f : V ≃ V, ∀ u v, G.Adj u v → ¬ H.Adj (f u) (f v) := by
  rcases shape with h|h
  · exact anyStarForest G H h strict
  rw [mul_comm] at strict
  obtain ⟨f, hf⟩ := anyStarForest H G h strict
  refine ⟨f.symm, ?_⟩
  intro u v g bad
  exact hf _ _ bad (by simpa using g)

end OreSeveralStars

#print axioms OreSeveralStars.eitherStarForest
