import AWGNSpanningMacroOwnScores
import AWGNPhysicalRankKEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent VectorBlock countSites gathered orthogBlocks)

theorem gathered_is_one_block_vector {d : Nat} (L : List (VectorBlock R d)) (i : Fin (countSites L)) :
    ∃ j : Fin L.length,∃ p : Fin (L.get j).count,gathered L i=(L.get j).vector p := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons A tail ih =>
    refine Fin.addCases (m:=A.count) (n:=countSites tail) ?_ ?_ i
    · intro j
      refine ⟨0,j,?_⟩
      change Fin.addCases A.vector (gathered tail) (Fin.castAdd _ j)=A.vector j
      rw [Fin.addCases_left]
    · intro j
      obtain ⟨k,p,H⟩ := ih j
      refine ⟨k.succ,p,?_⟩
      change Fin.addCases A.vector (gathered tail) (Fin.natAdd _ j)=(tail.get k).vector p
      rw [Fin.addCases_right]
      exact H

theorem countSites_eq_fold_counts {d : Nat} (L : List (VectorBlock R d)) :
    countSites L=(L.map (fun b=>b.count)).foldr (·+·) 0 := by
  induction L with
  | nil => rfl
  | cons a b ih => simp only [countSites,List.map_cons,List.foldr_cons,ih]

theorem three_proper_tail_axes {q d : Nat} (a : Fin q→Nat)
    (v : (i : Fin q)→Fin (a i+1)→Fin d→R)
    (ti : ∀ i,CoordinateIndependent (fun j : Fin (a i)=>v i j.succ))
    (orth : ∀ i j,i≠j→∀ p q,dot (v i p) (v j q)=0)
    (size : (List.ofFn a).foldr (·+·) 0=3) :
    ∃ pick : Fin 3→Sigma (fun i : Fin q=>Fin (a i+1)),
      CoordinateIndependent (fun j=>v (pick j).1 (pick j).2) := by
  classical
  let B := fun i : Fin q=>(⟨a i,fun j=>v i j.succ⟩ : VectorBlock R d)
  let L := List.ofFn B
  have hlen : L.length=q := List.length_ofFn
  have sz : countSites L=3 := by
    rw [countSites_eq_fold_counts]
    unfold L
    rw [List.map_ofFn]
    exact size
  have ort : L.Pairwise orthogBlocks := by
    apply List.pairwise_iff_getElem.mpr
    intro i j il jl lt
    let u : Fin q := ⟨i,by rwa [hlen] at il⟩
    let w : Fin q := ⟨j,by rwa [hlen] at jl⟩
    have E : L[i]=B u := by simp only [L,List.getElem_ofFn,u]
    have F : L[j]=B w := by simp only [L,List.getElem_ofFn,w]
    rw [E,F]
    intro m n
    exact orth u w (by intro z;have H:=congrArg Fin.val z;change i=j at H;omega) m.succ n.succ
  have indep : CoordinateIndependent (gathered L) := by
    apply AwgnFieldProjection.independent_gathered L _ ort
    intro D hD
    obtain ⟨i,E⟩ := List.mem_ofFn.mp hD
    rw [←E]
    exact ti i
  let g := fun i : Fin 3=>gathered L (Fin.cast sz.symm i)
  have gi : CoordinateIndependent g := independent_rows_cast sz.symm _ indep
  have any i : ∃ j : Sigma (fun i : Fin q=>Fin (a i+1)),g i=v j.1 j.2 := by
    obtain ⟨j,e,H⟩ := gathered_is_one_block_vector L (Fin.cast sz.symm i)
    let p : Fin q := Fin.cast hlen j
    have B' : L.get j=B p := by
      simp only [L,List.get_eq_getElem,List.getElem_ofFn]
      apply congrArg B
      exact Fin.ext rfl
    have C : (L.get j).count=a p := congrArg (fun a : VectorBlock R d=>a.count) B'
    let e' : Fin (a p) := Fin.cast C e
    refine ⟨⟨p,e'.succ⟩,H.trans ?_⟩
    change (L.get j).vector e=(B p).vector (Fin.cast C e)
    have castVector (X Y : VectorBlock R d) (e : X=Y) (j : Fin X.count) :
        X.vector j=Y.vector (Fin.cast (congrArg (fun a : VectorBlock R d=>a.count) e) j) := by
      cases e
      rfl
    exact castVector _ _ B' e
  let pick := fun i=>Classical.choose (any i)
  refine ⟨pick,?_⟩
  have E : (fun i=>v (pick i).1 (pick i).2)=g := funext (fun i=>(Classical.choose_spec (any i)).symm)
  rwa [E]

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
