import AWGNActualSingularFamilyIndependentRegularFive
import AWGNOneGuardPolarTerminalGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks countSites VectorBlock joinVectors)

def twoSimplexTailPick (rk : Fin 2→Nat) (hr : rk 0+rk 1=4) :
    Fin 4→Sigma (fun i : Fin 2=>Fin (rk i+1)) :=
  fun i=>Fin.addCases (fun j=>⟨0,j.succ⟩) (fun j=>⟨1,j.succ⟩) (Fin.cast hr.symm i)

structure HeightSevenOneGuardLabels {m d : Nat} (base : List (CentroidBlock m))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) (rk : Fin 2→Nat) (hr : rk 0+rk 1=4) where
  A : (i : Fin 2)→Fin (rk i+1)→CentroidBlock m
  D : Fin 1→CentroidBlock m
  am : ∀ i j,A i j∈base
  dm : ∀ i,D i∈base
  az : ∀ i j,ω (A i j)=0
  dz : ∀ i,ω (D i)=0
  ai : ∀ i,Function.Injective (A i)
  ad : ∀ i j k,D i≠A j k
  aa : ∀ i j,i≠j→∀ a b,A i a≠A j b
  eo : ∀ i a k,dot (v (A i a)) (v (D k))=0
  eOwn : ∀ i,CoordinateIndependent (fun j : Fin (rk i)=>v (A i j.succ))
  ei : CoordinateIndependent (fun i=>v (A (twoSimplexTailPick rk hr i).1 (twoSimplexTailPick rk hr i).2))
  dd : CoordinateIndependent (fun a=>v (D a))
  l : (i : Fin 2)→Fin (rk i+1)→R
  lp : ∀ i j,0<l i j
  lm : ∀ i,finSum (l i)=1
  lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0)
  aff : ∀ i (c : Fin (rk i+1)→R),finSum c=0→
    coordinates (fun j=>v (A i j)) c=(fun _=>0)→∀ j,c j=0

set_option maxHeartbeats 19000000 in
theorem actual_height_seven_one_guard_labels {m d h : Nat}
    (base HH : List (CentroidBlock m)) (Hn : HH.Nodup) (HS : HH⊆base) (len : HH.length=h)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (hz : ∀ i∈HH,ω i=0) (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (y : Fin h→Fin 5→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 5)} {O₀ : OriginData (fun i j=>y i j/u i) L₀}
    (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (r0 : countSites C₀.regularBlocks=1)
    (idx : Fin 2→Fin C₀.singularBlocks.length) (ii : Function.Injective idx)
    (rk : Fin 2→Nat) (hr : rk 0+rk 1=4)
    (sizes : ∀ i,(C₀.singularBlocks.get (idx i)).count=rk i+1) :
    Nonempty (HeightSevenOneGuardLabels base ω v rk hr) := by
  obtain ⟨D,dm,dz,A0,am0,az0,da0,DE0,dis0,ai0,orth0,l0,lp0,lm0,lz0,aff0,ind0,di,dind,dnonac⟩ :=
    actual_singular_family_local_tails_with_regular_five base HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO r0
  let S := C₀.singularBlocks
  have eq i : (S.get (idx i)).count-1+1=rk i+1 := by rw [sizes i];omega
  let I := fun i (j : Fin (rk i+1))=>Fin.cast (eq i).symm j
  let A := fun i j=>A0 (idx i) (I i j)
  let l := fun i j=>l0 (idx i) (I i j)
  have Ai i : Function.Injective (A i) := fun a b h=>Fin.ext
    (congrArg (fun j : Fin ((S.get (idx i)).count-1+1)=>j.val) (ai0 (idx i) h))
  have dis i j (ne : i≠j) a b : A i a≠A j b := dis0 _ _ (fun h=>ne (ii h)) _ _
  have lp i j : 0<l i j := lp0 _ _
  have lm i : finSum (l i)=1 := (cast_fin_sum (eq i).symm _).trans (lm0 _)
  have lz i : coordinates (fun j=>v (A i j)) (l i)=(fun _=>0) := by
    funext j
    let t := fun q=>l0 (idx i) q*v (A0 (idx i) q) j
    change finSum (fun k : Fin (rk i+1)=>t (Fin.cast (eq i).symm k))=0
    exact (cast_fin_sum (eq i).symm t).trans (congrFun (lz0 (idx i)) j)
  have aff i (c : Fin (rk i+1)→R) (cm : finSum c=0)
      (cv : coordinates (fun j=>v (A i j)) c=(fun _=>0)) : ∀ j,c j=0 := by
    let b := fun k=>c (Fin.cast (eq i) k)
    have b0 : finSum b=0 := (cast_fin_sum (eq i) c).trans cm
    have v0 : coordinates (fun j=>v (A0 (idx i) j)) b=(fun _=>0) := by
      funext t
      have e : (fun j=>b j*v (A0 (idx i) j) t)=(fun j=>c (Fin.cast (eq i) j)*v (A i (Fin.cast (eq i) j)) t) := by
        funext j
        simp only [b,A,I,Fin.cast_cast,Fin.cast_refl,id]
      change finSum _=0
      rw [e]
      exact (cast_fin_sum (eq i) (fun j=>c j*v (A i j) t)).trans (congrFun cv t)
    intro j
    have out := aff0 (idx i) b b0 v0 (I i j)
    simpa only [b,I,Fin.cast_cast,Fin.cast_refl,id] using out
  let V := fun i (j : Fin (rk i))=>v (A i j.succ)
  have vi i : CoordinateIndependent (V i) := by
    have e : (S.get (idx i)).count-1=rk i := by rw [sizes i];omega
    have E : (fun j : Fin (rk i)=>v (A0 (idx i) (Fin.cast e.symm j).succ))=V i := by
      funext j
      change v (A0 (idx i) (Fin.cast e.symm j).succ)=v (A0 (idx i) (I i j.succ))
      congr 2
    rw [←E]
    exact independent_rows_cast e.symm _ (ind0 (idx i))
  have o1 i j : dot (V 0 i) (V 1 j)=0 := orth0 _ _ (fun h=>by have E:=ii h;exact (show (0:Fin 2)≠1 by decide) E) _ _
  have vi2 : CoordinateIndependent (joinVectors (V 0) (V 1)) :=
    AwgnFieldProjection.independent_orthogonal_join _ _ (vi 0) (vi 1) o1
  have pickEq : (fun i=>v (A (twoSimplexTailPick rk hr i).1 (twoSimplexTailPick rk hr i).2))=
      (fun i=>joinVectors (V 0) (V 1) (Fin.cast hr.symm i)) := by
    funext i
    let T : Fin (rk 0+rk 1)→Sigma (fun i : Fin 2=>Fin (rk i+1)) :=
      Fin.addCases (fun j=>⟨0,j.succ⟩) (fun j=>⟨1,j.succ⟩)
    have eq k : v (A (T k).1 (T k).2)=joinVectors (V 0) (V 1) k :=
      Fin.addCases (motive:=fun k=>v (A (T k).1 (T k).2)=joinVectors (V 0) (V 1) k)
        (fun a=>by
          have H : T (Fin.castAdd (rk 1) a)=⟨0,a.succ⟩ := Fin.addCases_left a
          rw [H]
          simp only [joinVectors,Fin.addCases_left,V])
        (fun a=>by
          have H : T (Fin.natAdd (rk 0) a)=⟨1,a.succ⟩ := Fin.addCases_right a
          rw [H]
          simp only [joinVectors,Fin.addCases_right,V]) k
    exact eq (Fin.cast hr.symm i)
  exact ⟨⟨A,D,(fun i j=>am0 (idx i) (I i j)),dm,(fun i j=>az0 (idx i) (I i j)),dz,Ai,
    (fun i j k=>da0 i (idx j) (I j k)),dis,(fun i a k=>DE0 (idx i) (I i a) k),vi,
    (pickEq.symm ▸ independent_rows_cast hr.symm _ vi2),dind,l,lp,lm,lz,aff⟩⟩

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
