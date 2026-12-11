import AWGNFourteenthRankThreeTriangleNormalized

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 16000000 in
theorem five_active_three_space_circuit_restrict {d b f q a : Nat} (sum : q+b=5)
    (M : Fin q→Fin d→R) (g : Fin q→R) (G : Fin b→Fin d→R) (y : Fin f→Fin d→R)
    (I : Fin (a+1)→Fin (q+(b+f))) (Ii : Function.Injective I)
    (c : Fin (a+1)→R) :
    let V : Fin (q+(b+f))→Fin d→R := Fin.addCases M (Fin.addCases G y)
    let w : Fin (q+(b+f))→R := Fin.addCases g (Fin.addCases (fun _ : Fin b=>(0:R)) (fun _ : Fin f=>1))
    (∀ i,w (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (a=3→∀ j,(∀ i,I i≠j)→0<w j ∧ V j=(fun _=>0)) →
    let A : Fin 5→Fin d→R := fun i=>Fin.addCases M G (Fin.cast sum.symm i)
    let W : Fin 5→R := fun i=>Fin.addCases g (fun _ : Fin b=>(0:R)) (Fin.cast sum.symm i)
    ∃ J : Fin (a+1)→Fin 5,Function.Injective J ∧ (∀ i,W (J i)=0) ∧
      coordinates (fun i=>A (J i)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>A (J (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,J i≠j)→∀ i,dot (A (J i)) (A j)=0) ∧
      (∀ j i,dot (A (J i)) (y j)=0) ∧
      (a=3→∀ j,(∀ i,J i≠j)→0<W j ∧ A j=(fun _=>0)) ∧
      (a=3→∀ j,y j=(fun _=>0)) ∧
      (a=3→∀ j : Fin b,∃ i,J i=Fin.cast sum (Fin.natAdd q j)) := by
  intro V w iz cz bas ort full A W
  let T : Fin (q+b)→Fin (q+(b+f)) := Fin.addCases (Fin.castAdd (b+f)) (fun a=>Fin.natAdd q (Fin.castAdd f a))
  have valT i : (T i).val=i.val := Fin.addCases (motive:=fun i=>(T i).val=i.val)
    (fun a=>by simp only [T,Fin.addCases_left];rfl) (fun a=>by simp only [T,Fin.addCases_right];rfl) i
  have Ti : Function.Injective T := by
    intro a b e
    apply Fin.ext
    have h : (T a).val=(T b).val := congrArg Fin.val e
    exact (valT a).symm.trans (h.trans (valT b))
  let U (i : Fin 5) := T (Fin.cast sum.symm i)
  have Ui : Function.Injective U := by
    intro a b e
    have h : Fin.cast sum.symm a=Fin.cast sum.symm b := Ti e
    have v : (Fin.cast sum.symm a).val=(Fin.cast sum.symm b).val := congrArg Fin.val h
    exact Fin.ext v
  have vv i : V (U i)=A i := Fin.addCases (motive:=fun a=>V (T a)=Fin.addCases M G a)
    (fun a=>by simp only [T,V,Fin.addCases_left]) (fun a=>by simp only [T,V,Fin.addCases_right,Fin.addCases_left])
    (Fin.cast sum.symm i)
  have ww i : w (U i)=W i := Fin.addCases (motive:=fun a=>w (T a)=Fin.addCases g (fun _ : Fin b=>(0:R)) a)
    (fun a=>by simp only [T,w,Fin.addCases_left]) (fun a=>by simp only [T,w,Fin.addCases_right,Fin.addCases_left])
    (Fin.cast sum.symm i)
  have support i : w i=0→∃ j : Fin 5,i=U j := by
    refine Fin.addCases (motive:=fun i=>w i=0→∃ j : Fin 5,i=U j) ?_ ?_ i
    · intro a _
      refine ⟨Fin.cast sum (Fin.castAdd b a),?_⟩
      rw [show U (Fin.cast sum (Fin.castAdd b a))=T (Fin.castAdd b a) from congrArg T (Fin.ext rfl)]
      simp only [T,Fin.addCases_left]
    · intro a
      refine Fin.addCases (motive:=fun a=>w (Fin.natAdd q a)=0→∃ j : Fin 5,Fin.natAdd q a=U j) ?_ ?_ a
      · intro b _
        refine ⟨Fin.cast sum (Fin.natAdd q b),?_⟩
        rw [show U (Fin.cast sum (Fin.natAdd q b))=T (Fin.natAdd q b) from congrArg T (Fin.ext rfl)]
        simp only [T,Fin.addCases_right]
      · intro b e
        have z : (1:R)=0 := by simpa only [w,Fin.addCases_right] using e
        grind only
  classical
  let J i := Classical.choose (support (I i) (iz i))
  have je i : I i=U (J i) := Classical.choose_spec (support (I i) (iz i))
  have ji : Function.Injective J := fun a b e=>Ii ((je a).trans ((congrArg U e).trans (je b).symm))
  have ja i : V (I i)=A (J i) := by rw [je,vv]
  have jz i : W (J i)=0 := by rw [←ww,←je]; exact iz i
  have ob j (ne : ∀ i,J i≠j) i : dot (A (J i)) (A j)=0 := by
    have out k : I k≠U j := fun e=>ne k (Ui ((je k).symm.trans e))
    rw [←ja,←vv]
    exact ort (U j) out i
  have fOut j i : I i≠Fin.natAdd q (Fin.natAdd b j) := by
    intro e
    have h:=iz i
    rw [e] at h
    simp only [w,Fin.addCases_right] at h
    grind only
  have fin j i : dot (A (J i)) (y j)=0 := by
    rw [←ja]
    have e:=ort (Fin.natAdd q (Fin.natAdd b j)) (fOut j) i
    simpa only [V,Fin.addCases_right] using e
  have z j (h : a=3) (ne : ∀ i,J i≠j) : 0<W j ∧ A j=(fun _=>0) := by
    have out k : I k≠U j := fun e=>ne k (Ui ((je k).symm.trans e))
    simpa only [ww,vv] using full h (U j) out
  refine ⟨J,ji,jz,by simpa only [ja] using cz,fun j=>by simpa only [ja] using bas j,ob,fin,fun h j ne=>z j h ne,?_,?_⟩
  · intro h j
    simpa only [V,Fin.addCases_right] using (full h _ (fOut j)).2
  · intro h j
    by_cases ex : ∃ i,J i=Fin.cast sum (Fin.natAdd q j)
    · exact ex
    · have hb := (z (Fin.cast sum (Fin.natAdd q j)) h (fun i e=>ex ⟨i,e⟩)).1
      change (0:R)<Fin.addCases g (fun _ : Fin b=>(0:R)) (Fin.cast sum.symm (Fin.cast sum (Fin.natAdd q j))) at hb
      rw [show Fin.cast sum.symm (Fin.cast sum (Fin.natAdd q j))=Fin.natAdd q j from Fin.ext rfl,Fin.addCases_right] at hb
      grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
