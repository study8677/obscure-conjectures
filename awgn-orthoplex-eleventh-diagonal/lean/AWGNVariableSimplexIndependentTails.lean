import AWGNActualSingularFamilyIndependentRegularFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent VectorBlock countSites joinVectors)

set_option maxHeartbeats 13000000 in
theorem variable_simplex_independent_tails {e d : Nat} (L : List (VectorBlock R e))
    (P : ∀ i : Fin L.length,0<(L.get i).count)
    (A : (i : Fin L.length)→Fin ((L.get i).count-1+1)→Fin d→R)
    (AI : ∀ i,CoordinateIndependent (fun j : Fin ((L.get i).count-1)=>A i j.succ))
    (O : ∀ i j,i≠j→∀ u v,dot (A i u) (A j v)=0) :
    ∃ pick : Fin (countSites L-L.length)→Sigma (fun i : Fin L.length=>Fin ((L.get i).count-1+1)),
      CoordinateIndependent (fun j=>A (pick j).1 (pick j).2) := by
  induction L with
  | nil =>
    refine ⟨fun i=>Fin.elim0 i,?_⟩
    intro _ _ i
    exact Fin.elim0 i
  | cons B L ih =>
    let a := B.count-1
    let b := countSites L-L.length
    let g : Fin L.length→Fin (B::L).length := fun i=>i.succ
    have eq i : ((B::L).get (g i)).count=(L.get i).count := rfl
    have e0 : ((B::L).get 0).count=B.count := rfl
    have gp : ∀ i : Fin L.length,0<(L.get i).count := fun i=>eq i ▸ P (g i)
    let Ar : (i : Fin L.length)→Fin ((L.get i).count-1+1)→Fin d→R :=
      fun i j=>A (g i) (Fin.cast (by rw [eq]) j)
    have ArI i : CoordinateIndependent (fun j : Fin ((L.get i).count-1)=>Ar i j.succ) := by
      let e : (L.get i).count-1=((B::L).get (g i)).count-1 := by rw [eq]
      let B := fun j : Fin (((B::L).get (g i)).count-1)=>A (g i) j.succ
      have eqF : (fun j=>Ar i j.succ)=(fun j=>B (Fin.cast e j)) := by
        funext j
        apply congrArg (A (g i))
        exact Fin.ext rfl
      rw [eqF]
      exact independent_rows_cast e B (AI (g i))
    have ArO i j (ne : i≠j) u v : dot (Ar i u) (Ar j v)=0 :=
      O _ _ (fun h=>ne (Fin.succ_inj.mp h)) _ _
    obtain ⟨pick,PI⟩ := ih gp Ar ArI ArO
    have leCount (L' : List (VectorBlock R e)) (h : ∀ i : Fin L'.length,0<(L'.get i).count) :
        L'.length≤countSites L' := by
      induction L' with
      | nil => exact Nat.zero_le _
      | cons C L' ih =>
        have H := ih (fun i=>h i.succ)
        have C0 := h 0
        change 0<C.count at C0
        change L'.length+1≤C.count+countSites L'
        omega
    have sz : countSites (B::L)-(B::L).length=a+b := by
      have bb := leCount L gp
      have p0 := P 0
      change 0<B.count at p0
      change B.count+countSites L-(L.length+1)=(B.count-1)+(countSites L-L.length)
      omega
    let q0 : Fin a→Sigma (fun i : Fin (B::L).length=>Fin (((B::L).get i).count-1+1)) :=
      fun j=>⟨0,Fin.cast (by rw [e0]) j.succ⟩
    let qr : Fin b→Sigma (fun i : Fin (B::L).length=>Fin (((B::L).get i).count-1+1)) :=
      fun j=>⟨g (pick j).1,Fin.cast (by rw [eq]) (pick j).2⟩
    let Q := Fin.addCases (motive:=fun _=>Sigma (fun i : Fin (B::L).length=>Fin (((B::L).get i).count-1+1))) q0 qr
    have P0 : CoordinateIndependent (fun j=>A (q0 j).1 (q0 j).2) := AI 0
    have PA : ∀ i j,dot (A (q0 i).1 (q0 i).2) (A (qr j).1 (qr j).2)=0 :=
      fun i j=>O _ _ (Ne.symm (Fin.succ_ne_zero _)) _ _
    have eqQ : (fun t=>A (Q t).1 (Q t).2)=joinVectors
        (fun j=>A (q0 j).1 (q0 j).2) (fun j=>A (qr j).1 (qr j).2) := by
      funext t
      refine Fin.addCases (motive:=fun t=>A (Q t).1 (Q t).2=joinVectors
        (fun j=>A (q0 j).1 (q0 j).2) (fun j=>A (qr j).1 (qr j).2) t) ?_ ?_ t
      · intro j; rw [show Q (Fin.castAdd b j)=q0 j from Fin.addCases_left j]; simp only [joinVectors,Fin.addCases_left]
      · intro j; rw [show Q (Fin.natAdd a j)=qr j from Fin.addCases_right j]; simp only [joinVectors,Fin.addCases_right]
    refine ⟨fun i=>Q (Fin.cast sz i),independent_rows_cast sz (fun t=>A (Q t).1 (Q t).2) ?_⟩
    rw [eqQ]
    exact AwgnFieldProjection.independent_orthogonal_join _ _ P0 PI PA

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
