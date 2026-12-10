import AWGNAllPairedOrthonormalLimit
import AWGNFourthDiagonalDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock orthogBlocks)

theorem ofFn_fin_cast {α : Type} {n m : Nat} (e : n=m) (f : Fin m→α) :
    List.ofFn (fun z=>f (Fin.cast e z))=List.ofFn f := by
  cases e
  rfl

theorem split_pair_origins {m d : Nat} {V : Fin m→Fin d→R} {L : List (VectorBlock R d)}
    (O : OriginData V L) (ho : L.Pairwise orthogBlocks)
    (anti : ∀ B∈L, ∃ k : B.count=2,∀ j,B.vector (Fin.cast k.symm 0) j= -B.vector (Fin.cast k.symm 1) j) :
    ∃ P : List (Fin m×Fin m),
      P.flatMap (fun p=>[p.1,p.2])=O.flatten ∧
      (∀ p∈P,∀ j,V p.1 j= -V p.2 j) ∧
      P.Pairwise (fun a b=>dot (V a.1) (V b.1)=0) := by
  induction O with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | @cons B L ix hx tail ih =>
    obtain ⟨k,ak⟩ := anti B List.mem_cons_self
    obtain ⟨P,eq,ap,hp⟩ := ih (List.pairwise_cons.mp ho).2
      (fun C hC=>anti C (List.mem_cons_of_mem _ hC))
    let i := ix (Fin.cast k.symm 0)
    let j := ix (Fin.cast k.symm 1)
    have IList : List.ofFn ix=[i,j] := by
      have E : (fun z : Fin 2=>ix (Fin.cast k.symm z))=(fun z=>Fin.cases i (fun _=>j) z) := by
        funext z
        have H : z=0 ∨ z=1 := by omega
        rcases H with H|H <;> subst z <;> rfl
      have J := congrArg List.ofFn E
      have K := ofFn_fin_cast k.symm ix
      rw [K] at J
      rw [J]
      rfl
    refine ⟨(i,j)::P,?_,?_,?_⟩
    · simp only [List.flatMap_cons,OriginData.flatten,IList,eq]
    · intro p H z
      rcases List.mem_cons.mp H with H|H
      · subst p
        have a := congrFun (hx (Fin.cast k.symm 0)) z
        have b := congrFun (hx (Fin.cast k.symm 1)) z
        exact a.symm.trans ((ak z).trans (congrArg Neg.neg b))
      · exact ap p H z
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hp⟩
      intro p hpp
      have J : p.1∈tail.flatten := by
        rw [←eq]
        exact List.mem_flatMap.mpr ⟨p,hpp,by simp⟩
      obtain ⟨C,hC,kc,E⟩ := AwgnFieldProjection.origin_mem_recovers tail p.1 J
      have F := (List.pairwise_cons.mp ho).1 C hC (Fin.cast k.symm 0) kc
      rw [hx,E] at F
      exact F

theorem pair_flatten_perm {a : Type} (P : List (a×a)) :
    (P.map Prod.fst++P.map Prod.snd).Perm (P.flatMap (fun p=>[p.1,p.2])) := by
  induction P with
  | nil => simp
  | cons p P ih =>
    change (p.1::(P.map Prod.fst++p.2::P.map Prod.snd)).Perm
      (p.1::p.2::P.flatMap (fun p=>[p.1,p.2]))
    exact List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ ih))

theorem pair_flatten_length {a : Type} (P : List (a×a)) :
    (P.flatMap (fun p=>[p.1,p.2])).length=2*P.length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem permuted_list_index_inverse {n : Nat} (l : List (Fin n))
    (h : l.Perm (List.finRange n)) (len : l.length=n) :
    ∃ q : Fin n→Fin n, (∀ i,q (l.get (Fin.cast len.symm i))=i) ∧
      (∀ j,l.get (Fin.cast len.symm (q j))=j) := by
  classical
  let p := fun i : Fin n=>l.get (Fin.cast len.symm i)
  have sur (i : Fin n) : ∃ j : Fin n,p j=i := by
    obtain ⟨j,H⟩ := List.mem_iff_get.mp (h.symm.subset (List.mem_finRange i))
    exact ⟨Fin.cast len j,H⟩
  let q := fun i=>Classical.choose (sur i)
  have hq i := Classical.choose_spec (sur i)
  have nd := h.symm.nodup (List.nodup_finRange n)
  have hl (i j : Fin n) (H : p i=p j) : i=j := by
    have E : Fin.cast len.symm i=Fin.cast len.symm j := AwgnFieldProjection.listGet_inj l nd _ _ H
    exact Fin.ext (congrArg (fun j : Fin l.length=>j.val) E)
  exact ⟨q,fun i=>hl _ _ (hq (p i)),hq⟩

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
