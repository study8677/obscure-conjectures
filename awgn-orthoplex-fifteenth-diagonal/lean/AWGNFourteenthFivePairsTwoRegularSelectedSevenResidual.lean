import AWGNFourteenthActualFivePairsTwoRegularBeginSevenResidual
import AWGNTwoPolarSingleSupportCoordinates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 7200000 in
theorem FivePairsTwoRegularDivergentPacketSevenResidual.selected_branches {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {L : FivePairsTwoRegularLabelsSevenResidual base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FivePairsTwoRegularDivergentPacketSevenResidual base ω v L F y Z s K) :
    let b := fun i=>P.b (Fin.castAdd f i)
    (∃ r : Fin 5,(P.pk r).weight=0 ∧
      (∀ i,i≠r→0<(P.pk i).weight) ∧
      (∀ j,(P.pk r).val j= -(coordinates (fun a=>v (L.D a)) (b r) j)) ∧
      (∀ i,i≠r→∀ a,0<b r a→dot (v (L.D a)) (P.pk i).val=0) ∧
      (∀ i a,0<b r a→dot (v (L.D a)) (y i)=0) ∧
      ((∀ a,0<b r a) ∨ ∃ a,0<b r a ∧ b r (other_polar_label a)=0)) ∨
    (∃ r r' : Fin 5,r≠r' ∧ (P.pk r).weight=0 ∧ (P.pk r').weight=0 ∧
      dot (v (L.D 0)) (v (L.D 1))=0 ∧
      (∀ i,i≠r→i≠r'→0<(P.pk i).weight ∧ (∀ j,(P.pk i).val j=0)) ∧
      (∀ i j,y i j=0) ∧
      ∃ (a : Fin 2) (p q : R),0<p ∧ 0<q ∧
        (∀ j,(P.pk r).val j= -(p*v (L.D a) j)) ∧
        (∀ j,(P.pk r').val j= -(q*v (L.D (other_polar_label a)) j))) := by
  intro b
  let x : Fin (5+f)→Fin (n+7)→R := Fin.addCases (fun i=>(P.pk i).val) y
  let g : Fin (5+f)→R := Fin.addCases (fun i=>(P.pk i).weight) (fun _ : Fin f=>(1:R))
  have recover (r : Fin (5+f)) (z : g r=0) : ∃ i,r=Fin.castAdd f i := by
    revert z
    refine Fin.addCases (motive:=fun i=>g i=0→∃ j,i=Fin.castAdd f j) (fun i _=>⟨i,rfl⟩) ?_ r
    intro i z
    have e : (1:R)=0 := by simpa only [g,Fin.addCases_right] using z
    grind only
  have castInject (r r' : Fin 5) (H : Fin.castAdd f r=Fin.castAdd f r') : r=r' :=
    Fin.ext (congrArg (fun z : Fin (5+f)=>z.val) H)
  have finiteNe (i : Fin f) (r : Fin 5) : Fin.natAdd 5 i≠Fin.castAdd f r := by
    intro h
    have e := congrArg Fin.val h
    change 5+i.val=r.val at e
    omega
  have rep i : (P.pk i).val=(fun j=> -(coordinates (fun a=>v (L.D a)) (b i) j)) := by
    simpa only [x,Fin.addCases_left,b] using P.be (Fin.castAdd f i)
  have nonzero i (h : g (Fin.castAdd f i)=0) : ∃ a,0<b i a :=
    P.support (Fin.castAdd f i) h
  rcases P.route with single|⟨r,r',ne,z,z',cross,sep,rest⟩
  · left
    obtain ⟨r,z,rest,polar⟩ := single
    obtain ⟨i,rfl⟩ := recover r z
    refine ⟨i,by simpa only [g,Fin.addCases_left] using z,?_,fun j=>congrFun (rep i) j,?_,?_,?_⟩
    · intro j ne
      simpa only [g,Fin.addCases_left] using rest (Fin.castAdd f j) (fun e=>ne (castInject _ _ e))
    · intro j ne a ha
      simpa only [x,Fin.addCases_left] using polar (Fin.castAdd f j) (fun e=>ne (castInject _ _ e)) a ha
    · intro j a ha
      simpa only [x,Fin.addCases_right] using polar (Fin.natAdd 5 j) (finiteNe j i) a ha
    · exact two_polar_positive_single_or_double_support (b i) (P.b0 _) (nonzero i z)
  · right
    obtain ⟨i,rfl⟩ := recover r z
    obtain ⟨i',rfl⟩ := recover r' z'
    have ineq : i≠i' := fun h=>ne (congrArg (Fin.castAdd f) h)
    refine ⟨i,i',ineq,by simpa only [g,Fin.addCases_left] using z,
      by simpa only [g,Fin.addCases_left] using z',cross,?_,?_,?_⟩
    · intro j zi zj
      have T := rest (Fin.castAdd f j) (fun e=>zi (castInject _ _ e)) (fun e=>zj (castInject _ _ e))
      simp only [Fin.addCases_left] at T
      exact ⟨T.1,fun k=>congrFun T.2 k⟩
    · intro j k
      have T := rest (Fin.natAdd 5 j) (finiteNe j i) (finiteNe j i')
      simpa only [x,Fin.addCases_right] using congrFun T.2 k
    · obtain ⟨a,p,hp,q,hq,e,e'⟩ := two_polar_two_disjoint_directions
        (fun a=>v (L.D a)) (b i) (b i') (P.b0 _) (nonzero i z) (nonzero i' z') sep
      exact ⟨a,p,q,hp,hq,(fun k=>(congrFun (rep i) k).trans (e k)),
        (fun k=>(congrFun (rep i') k).trans (e' k))⟩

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
