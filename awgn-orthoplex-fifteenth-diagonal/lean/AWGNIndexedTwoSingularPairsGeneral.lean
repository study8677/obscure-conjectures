import AWGNIndexedRankWholeGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm OriginData VectorBlock IndexedRank CoordinateIndependent orthogBlocks)

theorem two_block_origin_labels_general {m d : Nat} {V : Fin m→Fin d→R}
    (A B : VectorBlock R d) (a2 : A.count=2) (b2 : B.count=2)
    (O : OriginData V [A,B]) (full : O.flatten.Perm (List.finRange m)) :
    ∃ p q : Fin 2→Fin m,
      (∀ i j,(Fin.addCases (motive:=fun _=>Fin m) (m:=2) (n:=2) p q) i =
        (Fin.addCases (motive:=fun _=>Fin m) (m:=2) (n:=2) p q) j→i=j) ∧
      (∀ i,A.vector (Fin.cast a2.symm i)=V (p i)) ∧
      (∀ i,B.vector (Fin.cast b2.symm i)=V (q i)) := by
  cases O with
  | cons p0 hp O1 =>
    cases O1 with
    | cons q0 hq O2 =>
      cases O2
      let p := fun i : Fin 2=>p0 (Fin.cast a2.symm i)
      let q := fun i : Fin 2=>q0 (Fin.cast b2.symm i)
      let pq : Fin 4→Fin m := Fin.addCases (motive:=fun _=>Fin m) (m:=2) (n:=2) p q
      have nd : (List.ofFn pq).Nodup := by
        have F := full.symm.nodup (List.nodup_finRange _)
        change (List.ofFn p0++(List.ofFn q0++[])).Nodup at F
        unfold pq
        rw [List.ofFn_add]
        simp only [Fin.addCases_right]
        have H : (fun i : Fin 2=>Fin.addCases (motive:=fun _=>Fin m) (m:=2) (n:=2) p q
            (Fin.castLE (Nat.le_add_right 2 2) i))=p := by
          funext i
          exact Fin.addCases_left i
        rw [H,ofFn_fin_cast a2.symm p0,ofFn_fin_cast b2.symm q0]
        simpa only [List.append_nil] using F
      exact ⟨p,q,injective_ofFn_nodup pq nd,fun i=>hp _,fun i=>hq _⟩

set_option maxHeartbeats 1050000 in
theorem indexed_extract_two_singular_pairs_general {m d : Nat} {V : Fin m→Fin d→R}
    {L : List (VectorBlock R d)} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (H : L.Pairwise orthogBlocks)
    (ns : C.singularCount=2) (reg : C.regularBlocks=[])
    (sz : ∀ b∈C.singularBlocks,b.count=2) :
    ∃ p q : Fin 2→Fin m,
      (∀ i j,(Fin.addCases (motive:=fun _=>Fin m) (m:=2) (n:=2) p q) i=
        (Fin.addCases (motive:=fun _=>Fin m) (m:=2) (n:=2) p q) j→i=j) ∧
      (¬CoordinateIndependent (fun i=>V (p i))) ∧
      (¬CoordinateIndependent (fun i=>V (q i))) ∧
      ∀ i j,dot (V (p i)) (V (q j))=0 := by
  obtain ⟨perm,orth,_,sing⟩ := indexed_rank_whole_geometry C H
  have len : C.singularBlocks.length=2 := C.anchor_count.2.trans ns
  obtain ⟨A,B,AB⟩ : ∃ A B,C.singularBlocks=[A,B] := by
    generalize E : C.singularBlocks = K at len
    cases K with
    | nil => simp at len
    | cons A tail =>
      cases tail with
      | nil => simp at len
      | cons B rest =>
        cases rest with
        | nil => exact ⟨A,B,rfl⟩
        | cons D S => simp at len
  have am : A∈C.singularBlocks := by rw [AB];simp
  have bm : B∈C.singularBlocks := by rw [AB];simp
  have a2 := sz A am
  have b2 := sz B bm
  let O' : OriginData V [A,B] := AB ▸ C.singularOrigins
  have flat_cast {P Q : List (VectorBlock R d)} (eq : P=Q) (O : OriginData V P) :
      (eq ▸ O : OriginData V Q).flatten=O.flatten := by cases eq;rfl
  have nilFlat {P : List (VectorBlock R d)} (eq : P=[]) (O : OriginData V P) : O.flatten=[] := by
    subst P
    cases O
    rfl
  rw [nilFlat reg C.regularOrigins,List.nil_append] at perm
  have ff : O'.flatten.Perm (List.finRange m) := by
    change (AB ▸ C.singularOrigins : OriginData V [A,B]).flatten.Perm _
    rw [flat_cast]
    exact perm.symm.trans full
  have orthAB : orthogBlocks A B := by
    rw [reg,List.nil_append,AB] at orth
    exact (List.pairwise_cons.mp orth).1 _ (by simp)
  obtain ⟨p,q,i,pE,qE⟩ := two_block_origin_labels_general A B a2 b2 O' ff
  have dep (D : VectorBlock R d) (d2 : D.count=2) (dm : D∈C.singularBlocks) (u : Fin 2→Fin m)
      (U : ∀ i,D.vector (Fin.cast d2.symm i)=V (u i)) :
      ¬CoordinateIndependent (fun i=>V (u i)) := by
    intro J
    have hh := independent_rows_cast d2 (fun i=>V (u i)) J
    have E i : V (u (Fin.cast d2 i))=D.vector i := by
      have Q := U (Fin.cast d2 i)
      simpa only [Fin.cast_cast,Fin.cast_refl,id] using Q.symm
    have J' : CoordinateIndependent D.vector := by rwa [funext E] at hh
    exact sing D dm J'
  exact ⟨p,q,i,dep A a2 am p pE,dep B b2 bm q qE,
    fun i j=>by rw [←pE,←qE];exact orthAB _ _⟩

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
