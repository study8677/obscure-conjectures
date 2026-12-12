import AWGNFourteenthAfterHeightEightThreePairsTwoGuardInitialOpposed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent dot)

def threeCoverTwoGuardCoverTag (i : Fin 3) : Fin 5 := Fin.castAdd 2 i
def threeCoverTwoGuardGuardTag (i : Fin 2) : Fin 5 := Fin.natAdd 3 i

private def labels2 (x y : Fin 5) : Fin 2→Fin 5 := Fin.cases x (fun _=>y)
private def labels3 (x y z : Fin 5) : Fin 3→Fin 5 := Fin.cases x (labels2 y z)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
private theorem finitePair (x y : Fin 5) : x≠y →
    ((∃ i j : Fin 3,i≠j ∧ ∀ a,labels2 x y a=threeCoverTwoGuardCoverTag i ∨ labels2 x y a=threeCoverTwoGuardCoverTag j) ∨
    (∃ i : Fin 3,∃ d : Fin 2,∀ a,labels2 x y a=threeCoverTwoGuardCoverTag i ∨ labels2 x y a=threeCoverTwoGuardGuardTag d) ∨
    (∀ a,∃ d : Fin 2,labels2 x y a=threeCoverTwoGuardGuardTag d)) := by
  revert x y
  decide

set_option maxRecDepth 9000 in
set_option maxHeartbeats 12000000 in
private theorem finiteTriple (x y z : Fin 5) : x≠y → x≠z → y≠z →
    ((∀ a,∃ i : Fin 3,labels3 x y z a=threeCoverTwoGuardCoverTag i) ∨
    (∃ i j : Fin 3,∃ d : Fin 2,i≠j ∧
      ∀ a,labels3 x y z a=threeCoverTwoGuardCoverTag i ∨ labels3 x y z a=threeCoverTwoGuardCoverTag j ∨ labels3 x y z a=threeCoverTwoGuardGuardTag d) ∨
    (∃ i : Fin 3,∀ a,labels3 x y z a=threeCoverTwoGuardCoverTag i ∨ ∃ d : Fin 2,labels3 x y z a=threeCoverTwoGuardGuardTag d)) := by
  revert x y z
  decide

private theorem eqPair (I : Fin 2→Fin 5) : labels2 (I 0) (I 1)=I := by
  funext a
  rcases (by decide : ∀ a : Fin 2,a=0 ∨ a=1) a with rfl|rfl <;> rfl
private theorem eqTriple (I : Fin 3→Fin 5) : labels3 (I 0) (I 1) (I 2)=I := by
  funext a
  rcases (by decide : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) a with rfl|rfl|rfl <;> rfl

set_option maxHeartbeats 12000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_pairs_two_guards_remaining_mixed_initial {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=2)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
      Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
    let g : Fin (B.q+(B.b+f))→R :=
      Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    ∀ (a : Nat) (I : Fin (a+1)→Fin (B.q+(B.b+f))) (c : Fin (a+1)→R),
    1≤a → a≤2 → Function.Injective I → (∀ i,g (I i)=0) → (∀ i,0<c i) →
    coordinates (fun i=>V (I i)) c=(fun _=>0) →
    ¬(a=2 ∧ ∀ i,∃ k,I i=Fin.castAdd (B.b+f) k) →
    ¬(∃ i j : Fin B.q,∃ d : Fin B.b,i≠j ∧ a=2 ∧ ∀ u,∃ v,B.twoPairsOneGuardIndices d i j v=I u) →
    ¬(∃ i : Fin B.q,a=2 ∧ ∀ u,∃ v,B.onePairTwoGuardIndices hb i v=I u) →
    ¬(∃ i j : Fin B.q,i≠j ∧ a=1 ∧
      ∀ u,∃ v,Fin.cases (Fin.castAdd (B.b+f) i) (fun _ : Fin 1=>Fin.castAdd (B.b+f) j) v=I u) →
    ∃ (_eq : a=1) (i : Fin B.q) (d : Fin B.b),∀ u : Fin (a+1),
      ∃ v : Fin 2,Fin.cases (Fin.castAdd (B.b+f) i) (fun _ : Fin 1=>Fin.natAdd B.q (Fin.castAdd f d)) v=I u := by
  intro V g a I c lo hi ii iz cp cz np nm nb nn
  have valid u : (I u).val<5 := by
    have allowed (k : Fin (B.q+(B.b+f))) : g k=0 → k.val<5 := by
      refine Fin.addCases (motive:=fun k=>g k=0→k.val<5) ?_ ?_ k
      · intro k _
        have h:=k.isLt
        change k.val<5
        omega
      · intro k
        refine Fin.addCases (motive:=fun k=>g (Fin.natAdd B.q k)=0→(Fin.natAdd B.q k).val<5) ?_ ?_ k
        · intro k _
          have h:=k.isLt
          change B.q+k.val<5
          omega
        · intro k e
          have p : (1:R)=0 := by simpa only [g,Fin.addCases_right] using e
          grind only
    exact allowed _ (iz u)
  let J (u : Fin (a+1)) : Fin 5 := ⟨(I u).val,valid u⟩
  have Ji : Function.Injective J := fun _ _ h=>ii (Fin.ext (congrArg (fun z : Fin 5=>z.val) h))
  let atC (i : Fin 3) : Fin B.q := Fin.cast hq.symm i
  let atD (i : Fin 2) : Fin B.b := Fin.cast hb.symm i
  have tagC u i (e : J u=threeCoverTwoGuardCoverTag i) : I u=Fin.castAdd (B.b+f) (atC i) :=
    Fin.ext (congrArg (fun z : Fin 5=>z.val) e)
  have tagD u d (e : J u=threeCoverTwoGuardGuardTag d) : I u=Fin.natAdd B.q (Fin.castAdd f (atD d)) := by
    apply Fin.ext
    have same := congrArg Fin.val e
    change (I u).val=3+d.val at same
    change (I u).val=B.q+d.val
    omega
  have tagCN i j (ne : i≠j) : atC i≠atC j := fun e=>ne (Fin.ext (congrArg (fun z : Fin B.q=>z.val) e))
  rcases (show a=1 ∨ a=2 from by omega) with alt|alt
  · subst a
    have case2 := finitePair (J 0) (J 1) (fun e=>(by decide : (0:Fin 2)≠1) (Ji e))
    rw [eqPair] at case2
    rcases case2 with ⟨i,j,ne,mem⟩|⟨i,d,mem⟩|raw
    · exfalso
      refine nn ⟨atC i,atC j,tagCN i j ne,rfl,fun u=>?_⟩
      rcases mem u with h|h
      · exact ⟨0,(tagC u i h).symm⟩
      · exact ⟨1,(tagC u j h).symm⟩
    · refine ⟨rfl,atC i,atD d,fun u=>?_⟩
      rcases mem u with h|h
      · exact ⟨0,(tagC u i h).symm⟩
      · exact ⟨1,(tagD u d h).symm⟩
    · exfalso
      classical
      let s a := atD (Classical.choose (raw a))
      have si : Function.Injective s := by
        intro u v h
        have e u := tagD u _ (Classical.choose_spec (raw u))
        apply ii
        rw [e u,e v]
        exact congrArg (fun k=>Fin.natAdd B.q (Fin.castAdd f k)) h
      have ind := independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd s si
      have ve a : V (I a)=v (B.D (s a)) := by
        rw [tagD a _ (Classical.choose_spec (raw a))]
        simp only [V,s,Fin.addCases_right,Fin.addCases_left]
      have eq : coordinates (fun a=>v (B.D (s a))) c=(fun _=>0) := by
        rw [show (fun a=>v (B.D (s a)))=(fun a=>V (I a)) from funext (fun a=>(ve a).symm)]
        exact cz
      have zero := ind c (congrFun eq) 0
      have pos := cp 0
      grind only
  · subst a
    exfalso
    have case3 := finiteTriple (J 0) (J 1) (J 2) (fun e=>(by decide : (0:Fin 3)≠1) (Ji e))
      (fun e=>(by decide : (0:Fin 3)≠2) (Ji e)) (fun e=>(by decide : (1:Fin 3)≠2) (Ji e))
    rw [eqTriple] at case3
    rcases case3 with pure|⟨i,j,d,ne,mem⟩|⟨i,mem⟩
    · exact np ⟨rfl,fun a=>let ⟨i,e⟩ := pure a; ⟨atC i,tagC a i e⟩⟩
    · refine nm ⟨atC i,atC j,atD d,tagCN i j ne,rfl,fun a=>?_⟩
      rcases mem a with e|e|e
      · exact ⟨0,(tagC a i e).symm⟩
      · exact ⟨1,(tagC a j e).symm⟩
      · exact ⟨2,(tagD a d e).symm⟩
    · refine nb ⟨atC i,rfl,fun a=>?_⟩
      rcases mem a with e|⟨d,e⟩
      · exact ⟨0,(tagC a i e).symm⟩
      · exact ⟨d.succ,(tagD a d e).symm⟩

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
