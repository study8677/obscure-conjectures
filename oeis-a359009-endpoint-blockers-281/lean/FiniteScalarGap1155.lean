import IntCapSound

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing
variable {R : Type} [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]

theorem finite_floor1155 (T : List R) (x : R) (ex : ∃ y,y∈T∧y<x) :
    ∃ l,l∈T ∧ l<x ∧ ∀ z,z∈T→z<x→z≤l := by
  classical
  induction T with
  | nil => obtain ⟨v,h,_⟩ := ex; simp at h
  | cons t S ih =>
    by_cases pre : ∃ y,y∈S∧y<x
    · obtain ⟨q,qm,qx,Q⟩ := ih pre
      by_cases high : q<t ∧ t<x
      · exact ⟨t,List.mem_cons_self,high.2,fun z zm zx=>
          (List.mem_cons.mp zm).elim (fun e=>e ▸ Std.le_refl _)
            (fun h=>Std.le_trans (Q z h zx) (Std.le_of_lt high.1))⟩
      · exact ⟨q,List.mem_cons_of_mem _ qm,qx,fun z zm zx=>
          (List.mem_cons.mp zm).elim (fun e=>by subst z;grind only)
            (fun h=>Q z h zx)⟩
    · obtain ⟨v,vm,vx⟩ := ex
      have eq : v=t := (List.mem_cons.mp vm).resolve_right (fun z=>pre ⟨v,z,vx⟩)
      exact ⟨t,List.mem_cons_self,eq ▸ vx, fun z zm zx=>
        (List.mem_cons.mp zm).elim (fun j=>j ▸ Std.le_refl _) (fun j=>False.elim (pre ⟨z,j,zx⟩))⟩

theorem finite_ceiling1155 (T : List R) (x : R) (ex : ∃ y,y∈T∧x<y) :
    ∃ l,l∈T ∧ x<l ∧ ∀ z,z∈T→x<z→l≤z := by
  classical
  induction T with
  | nil => obtain ⟨v,h,_⟩ := ex; simp at h
  | cons t S ih =>
    by_cases post : ∃ y,y∈S∧x<y
    · obtain ⟨q,qm,qx,Q⟩ := ih post
      by_cases low : t<q ∧ x<t
      · exact ⟨t,List.mem_cons_self,low.2,fun z zm zx=>
          (List.mem_cons.mp zm).elim (fun e=>e ▸ Std.le_refl _)
            (fun h=>Std.le_trans (Std.le_of_lt low.1) (Q z h zx))⟩
      · exact ⟨q,List.mem_cons_of_mem _ qm,qx,fun z zm zx=>
          (List.mem_cons.mp zm).elim (fun e=>by subst z;grind only)
            (fun h=>Q z h zx)⟩
    · obtain ⟨v,vm,vx⟩ := ex
      have eq : v=t := (List.mem_cons.mp vm).resolve_right (fun z=>post ⟨v,z,vx⟩)
      exact ⟨t,List.mem_cons_self,eq ▸ vx,fun z zm zx=>
        (List.mem_cons.mp zm).elim (fun j=>j ▸ Std.le_refl _) (fun j=>False.elim (post ⟨z,j,zx⟩))⟩

theorem finite_gap1155 (T : List R) (a x b : R) (am : a∈T) (bm : b∈T)
    (ax : a<x) (xb : x<b) (xt : x∉T) :
    ∃ l u, l∈T ∧ u∈T ∧ a≤l ∧ l<x ∧ x<u ∧ u≤b ∧ ∀ z,l<z→z<u→z∉T := by
  obtain ⟨l,lm,lx,L⟩ := finite_floor1155 T x ⟨a,am,ax⟩
  obtain ⟨u,um,xu,U⟩ := finite_ceiling1155 T x ⟨b,bm,xb⟩
  refine ⟨l,u,lm,um,L a am ax,lx,xu,U b bm xb,?_⟩
  intro z lz zu zm
  by_cases zx : z=x
  · exact xt (zx ▸ zm)
  · by_cases hz : z<x
    · have F := L z zm hz
      grind only
    · have F := U z zm (by grind only)
      grind only

#print axioms finite_gap1155
end Recovery1155
