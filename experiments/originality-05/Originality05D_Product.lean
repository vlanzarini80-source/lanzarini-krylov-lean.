import Originality05D_Edges
namespace Lanzarini.Originality05D
open Finset
noncomputable section

def edgeIndex (h : ℕ → ℕ) (r : ℕ) := min (h r) (h (r+1))

theorem edge_fiber_card (h : ℕ → ℕ) (N j : ℕ) (hu : stepUnit h N) :
    ((range N).filter (fun r => edgeIndex h r=j)).card =
      upCount h N j + downCount h N j := by
  let U := (range N).filter (fun r => h r=j ∧ h (r+1)=j+1)
  let D := (range N).filter (fun r => h r=j+1 ∧ h (r+1)=j)
  have he : (range N).filter (fun r => edgeIndex h r=j) = U ∪ D := by
    ext r
    simp only [mem_filter,mem_union,U,D,edgeIndex]
    constructor
    · rintro ⟨hr,hm⟩
      rcases hu r (mem_range.mp hr) with hh | hh
      · left
        rw [min_eq_left (by omega)] at hm
        exact ⟨hr,hm,by omega⟩
      · right
        rw [min_eq_right (by omega)] at hm
        exact ⟨hr,by omega,hm⟩
    · rintro (⟨hr,h1,h2⟩ | ⟨hr,h1,h2⟩)
      · simp [hr,h1,h2]
      · simp [hr,h1,h2]
  have hd : Disjoint U D := by
    apply disjoint_left.mpr
    intro r hr hr'
    simp only [U,D,mem_filter] at hr hr'
    omega
  rw [he,card_union_of_disjoint hd]
  rfl

theorem closed_edge_product {R : Type*} [CommMonoid R]
    (h : ℕ → ℕ) (N p : ℕ) (hu : stepUnit h N)
    (hc : h N=h 0) (hb : ∀ r<N, edgeIndex h r<p) (b : ℕ → R) :
    (∏ r ∈ range N, b (edgeIndex h r)) =
      ∏ j ∈ range p, ((b j)^2) ^ (upCount h N j) := by
  rw [← prod_fiberwise_of_maps_to (s:=range N) (t:=range p)
    (g:=edgeIndex h) (fun r hr => mem_range.mpr (hb r (mem_range.mp hr))) (fun r => b (edgeIndex h r))]
  apply prod_congr rfl
  intro j hj
  have he : (∏ r ∈ (range N).filter (fun r => edgeIndex h r=j), b (edgeIndex h r)) =
      ∏ _r ∈ (range N).filter (fun r => edgeIndex h r=j), b j := by
    apply prod_congr rfl
    intro r hr
    rw [(mem_filter.mp hr).2]
  rw [he,prod_const,edge_fiber_card h N j hu,closed_crossing_balance h N j hu hc,
    ← two_mul, pow_mul]

theorem closed_degree (h : ℕ → ℕ) (p m : ℕ) (hu : stepUnit h (2*p))
    (hc : h (2*p)=h 0) (hb : ∀ r : ℕ, r < 2*p → edgeIndex h r < m) :
    ∑ j ∈ range m, upCount h (2*p) j = p := by
  have he : (∑ j ∈ range m, ((range (2*p)).filter (fun r => edgeIndex h r=j)).card) = 2*p := by
    simpa using (sum_fiberwise_of_maps_to (s:=range (2*p)) (t:=range m)
      (g:=edgeIndex h) (fun r hr => mem_range.mpr (hb r (mem_range.mp hr))) (fun _ => (1:ℕ)))
  simp_rw [edge_fiber_card h (2*p) _ hu, ← closed_crossing_balance h (2*p) _ hu hc] at he
  rw [sum_add_distrib] at he
  omega

theorem unit_height_bound (h : ℕ → ℕ) (N : ℕ) (hu : stepUnit h N)
    (h0 : h 0=0) (hc : h N=0) (r : ℕ) (hr : r≤N) : h r≤r ∧ h r≤N-r := by
  have hleft (t : ℕ) (ht : t≤N) : h t≤t := by
    induction t with
    | zero => simp [h0]
    | succ t ih =>
      have hs := hu t (by omega)
      have := ih (by omega)
      omega
  have hright (t : ℕ) (ht : t≤N) : h (N-t)≤t := by
    induction t with
    | zero => simp [hc]
    | succ t ih =>
      have hs := hu (N-(t+1)) (by omega)
      have he : N-(t+1)+1=N-t := by omega
      rw [he] at hs
      have := ih (by omega)
      omega
  refine ⟨hleft r hr,?_⟩
  have hh := hright (N-r) (by omega)
  rwa [show N-(N-r)=r by omega] at hh

theorem dyck_edge_bound (h : ℕ → ℕ) (p : ℕ) (hu : stepUnit h (2*p))
    (h0 : h 0=0) (hc : h (2*p)=0) (r : ℕ) (hr : r<2*p) :
    edgeIndex h r < p := by
  have ha := unit_height_bound h (2*p) hu h0 hc r (by omega)
  have hb := unit_height_bound h (2*p) hu h0 hc (r+1) (by omega)
  rcases hu r hr with hh | hh
  · rw [edgeIndex,min_eq_left (by omega)]
    omega
  · rw [edgeIndex,min_eq_right (by omega)]
    omega

#print axioms edge_fiber_card
#print axioms closed_edge_product
#print axioms closed_degree
#print axioms unit_height_bound
#print axioms dyck_edge_bound
end
end Lanzarini.Originality05D
