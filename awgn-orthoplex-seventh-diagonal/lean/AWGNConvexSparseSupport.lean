import AWGNConvexHullMinimum
import AWGNPlanarGeneralSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_add finSum_sub finSum_scale)

noncomputable def realListSum {α : Type} (L : List α) (f : α→R) : R :=
  (L.map f).foldr (·+·) 0

theorem real_list_sum_by_get {α : Type} (L : List α) (f : α→R) :
    realListSum L f=finSum (fun i=>f (L.get i)) := by
  unfold realListSum finSum
  change (L.map f).foldr (·+·) 0=(List.ofFn (f ∘ L.get)).foldr (·+·) 0
  rw [←List.map_ofFn]
  have e : List.ofFn L.get=L := List.ofFn_getElem
  rw [e]

theorem real_list_sum_erase_zero {α : Type} [DecidableEq α] (L : List α)
    (f : α→R) (i : α) (im : i∈L) (fi : f i=0) :
    realListSum (L.erase i) f=realListSum L f := by
  have P := fold_perm f (List.perm_cons_erase im)
  simpa only [realListSum,List.map_cons,List.foldr_cons,fi,AwgnFieldToolkit.zero_add] using P.symm

theorem real_list_sum_sub_scale {α : Type} (L : List α) (f g : α→R) (a : R) :
    realListSum L (fun i=>f i-a*g i)=realListSum L f-a*realListSum L g := by
  rw [real_list_sum_by_get,real_list_sum_by_get,real_list_sum_by_get,finSum_sub,finSum_scale]

/-- A convex representation on distinct original indices can be pruned
to at most d+1 indices. The original centroid and exact total mass stay fixed. -/
theorem convex_sparse_list_support {α : Type} {d : Nat}
    (z : α→Fin d→R) (L : List α) (wn : L.Nodup)
    (w : α→R) (w0 : ∀ i∈L,0≤w i) (w1 : realListSum L w=1)
    (u : Fin d→R) (wu : ∀ j,realListSum L (fun i=>w i*z i j)=u j) :
    ∃ S : List α, S.Nodup ∧ S⊆L ∧ S.length≤d+1 ∧
      ∃ v : α→R,(∀ i∈S,0≤v i) ∧ realListSum S v=1 ∧
        ∀ j,realListSum S (fun i=>v i*z i j)=u j := by
  classical
  generalize N : L.length=n
  induction n using Nat.strongRecOn generalizing L w with
  | ind n ih =>
    by_cases small : n≤d+1
    · exact ⟨L,wn,fun _ h=>h,by omega,w,w0,w1,wu⟩
    · let rows : Fin L.length→Fin (d+1)→R := fun i=>Fin.cases 1 (z (L.get i))
      have dep : ¬AwgnFieldProjection.CoordinateIndependent rows := fun h=>small (by
        have H := AwgnFieldProjection.ambient_dimension_bound rows h
        omega)
      have nex : ∃ a : Fin L.length→R,(∀ j,finSum (fun i=>a i*rows i j)=0) ∧ ∃ i,a i≠0 := by
        by_cases E : ∃ a : Fin L.length→R,(∀ j,finSum (fun i=>a i*rows i j)=0) ∧ ∃ i,a i≠0
        · exact E
        · exfalso; apply dep
          intro a h i
          by_cases D : a i=0
          · exact D
          · exact False.elim (E ⟨a,h,i,D⟩)
      obtain ⟨a,ah,i,ai⟩ := nex
      have aS : finSum a=0 := by
        simpa only [rows,Fin.cases_zero,Lean.Grind.Semiring.mul_one] using ah 0
      have aZ j : finSum (fun i=>a i*z (L.get i) j)=0 := ah j.succ
      have ap : ∃ i,0<a i := by
        by_cases H : ∃ i,0<a i
        · exact H
        · have u0 j : 0≤ -a j := by have N : ¬0<a j := fun p=>H ⟨j,p⟩;grind only
          have M := finite_sum_entry_le (fun j=> -a j) u0 i
          have eq : (fun j=> -a j)=(fun j=>(-1:R)*a j) := by funext j;grind only
          rw [eq,finSum_scale,aS] at M
          have Q := u0 i
          grind only
      let ac (x : α) := if e : ∃ i,L.get i=x then a (Classical.choose e) else 0
      have acg i : ac (L.get i)=a i := by
        have e : ∃ j,L.get j=L.get i := ⟨i,rfl⟩
        simp only [ac,dite_eq_left e]
        congr 1
        exact nodup_list_get_inj wn _ _ (Classical.choose_spec e)
      have ac0 : realListSum L ac=0 := by
        rw [real_list_sum_by_get]
        simpa only [acg] using aS
      have acZ j : realListSum L (fun i=>ac i*z i j)=0 := by
        rw [real_list_sum_by_get]
        simpa only [acg] using aZ j
      let pairs := L.map (fun x=>(w x,ac x))
      have pp : ∃ x∈pairs,0<x.2 := by
        obtain ⟨j,jp⟩ := ap
        exact ⟨_,List.mem_map.mpr ⟨L.get j,L.get_mem j,rfl⟩,by change 0<ac (L.get j);rwa [acg]⟩
      have p0 : ∀ x∈pairs,0≤x.1 := by
        intro x xm
        obtain ⟨j,jm,rfl⟩ := List.mem_map.mp xm
        exact w0 j jm
      obtain ⟨t,t0,hb,b,bm,bp,bz⟩ := PlanarAux.simplex_first_boundary pairs p0 pp
      obtain ⟨p,pm,e⟩ := List.mem_map.mp bm
      let v := fun i=>w i-t*ac i
      have v0 i (im : i∈L) : 0≤v i := hb (w i,ac i) (List.mem_map.mpr ⟨i,im,rfl⟩)
      have vz : v p=0 := by rw [←e] at bz;exact bz
      have v1 : realListSum L v=1 := by
        unfold v
        rw [real_list_sum_sub_scale,w1,ac0,AwgnFieldToolkit.mul_zero]
        grind only
      have vZ j : realListSum L (fun i=>v i*z i j)=u j := by
        have H : (fun i=>v i*z i j)=(fun i=>w i*z i j-t*(ac i*z i j)) := by funext i;dsimp [v];grind only
        rw [H,real_list_sum_sub_scale,wu,acZ,AwgnFieldToolkit.mul_zero]
        grind only
      let M := L.erase p
      have ML : M.length=n-1 := by dsimp [M];rw [List.length_erase_of_mem pm,N]
      have MS : M⊆L := fun _ h=>List.erase_subset h
      have vm : realListSum M v=1 := (real_list_sum_erase_zero L v p pm vz).trans v1
      have vM j : realListSum M (fun i=>v i*z i j)=u j :=
        (real_list_sum_erase_zero L _ p pm (by rw [vz,AwgnFieldToolkit.zero_mul])).trans (vZ j)
      obtain ⟨S,Sn,Sm,Slen,V,V0,V1,Vz⟩ := ih (n-1) (by omega) M (wn.erase p) v
        (fun i h=>v0 i (MS h)) vm vM ML
      exact ⟨S,Sn,fun _ h=>MS (Sm h),Slen,V,V0,V1,Vz⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
