import AWGNThreeRayPairsExplicit
import AWGNFourteenthHeightEightSecondaryOpposedPairTwoSpares
import AWGNFourteenthHeightEightSecondaryOpposedTriangleTwoSpares
import AWGNPositiveCircuitWeightView

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 15000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_one_activated_pure_secondary_opposition {m n f h a : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=3) (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (lo : 1≤a) (I : Fin (a+1)→Fin (2+(2+f))) (Ii : Function.Injective I) (c : Fin (a+1)→R) (cp : ∀ i,0<c i) :
    let p := (P.cov j).pk
    let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases (Fin.cases O.val (fun _ : Fin 1=>p.val))
      (Fin.addCases (fun k=>v (B.D (l k))) y)
    let g : Fin (2+(2+f))→R := Fin.addCases (Fin.cases O.weight (fun _ : Fin 1=>p.weight))
      (Fin.addCases (fun _ : Fin 2=>0) (fun _ : Fin f=>1))
    (∀ i,g (I i)=0) → coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    (∀ i k,I i≠Fin.natAdd 2 (Fin.castAdd f k)) →
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro p V g Iz cz bas ort avoid
  let M := fun k : Fin 2=>Fin.castAdd (2+f) k
  let D := fun k : Fin 2=>Fin.natAdd 2 (Fin.castAdd f k)
  let F := fun k : Fin f=>Fin.natAdd 2 (Fin.natAdd 2 k)
  have use i : ∃ k,M k=I i := by
    have e := Iz i
    generalize hi : I i=z at e
    revert e
    refine Fin.addCases (motive:=fun z=>(I i=z)→g z=0→∃ k,M k=z) ?_ ?_ z hi
    · exact fun k _ _=>⟨k,rfl⟩
    · intro k
      refine Fin.addCases (motive:=fun k=>I i=Fin.natAdd 2 k→g (Fin.natAdd 2 k)=0→∃ t,M t=Fin.natAdd 2 k) ?_ ?_ k
      · exact fun k h _=>False.elim (avoid i k h)
      · intro k _ h
        have hf : (1:R)=0 := by simpa only [g,Fin.addCases_right] using h
        grind only
  have wF i k : I i≠F k := by
    intro e
    have h := Iz i
    rw [e] at h
    simp only [g,F,Fin.addCases_right] at h
    grind only
  let K' := fun i=>Classical.choose (use i)
  have Kr i := Classical.choose_spec (use i)
  have Ki : Function.Injective K' := fun a b eq=>Ii ((Kr a).symm.trans ((congrArg M eq).trans (Kr b)))
  have au := fin_injective_length_le K' Ki
  have a1 : a=1 := by omega
  subst a
  have surj := fin_self_injection_surjective K' Ki
  let j0 := Classical.choose (surj 0)
  let j1 := Classical.choose (surj 1)
  have ji0 : I j0=M 0 := (Kr j0).symm.trans (congrArg M (Classical.choose_spec (surj 0)))
  have ji1 : I j1=M 1 := (Kr j1).symm.trans (congrArg M (Classical.choose_spec (surj 1)))
  have zz0 : O.weight=0 := by have h:=Iz j0;rw [ji0] at h;exact h
  have zz1 : p.weight=0 := by have h:=Iz j1;rw [ji1] at h;exact h
  have rew0 : V (I j0)=O.val := by rw [ji0];rfl
  have rew1 : V (I j1)=p.val := by rw [ji1];rfl
  have xp : PositivePairCancellation O.val p.val := by
    let perm : Fin 2→Fin 2 := Fin.cases j0 (fun _=>j1)
    have ne : j0≠j1 := by
      intro eq
      rw [eq,ji1] at ji0
      exact Nat.noConfusion (congrArg (fun k : Fin (2+(2+f))=>k.val) ji0)
    have pi : Function.Injective perm := by
      intro i j h
      have cases : ∀ i : Fin 2,i=0 ∨ i=1 := by decide
      rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl
      · rfl
      · exact False.elim (ne h)
      · exact False.elim (ne h.symm)
      · rfl
    have eq : (fun i=>V (I (perm i)))=Fin.cases O.val (fun _ : Fin 1=>p.val) := by
      funext i
      refine Fin.cases (motive:=fun i=>V (I (perm i))=Fin.cases O.val (fun _ : Fin 1=>p.val) i)
        rew0 (fun u=>rew1) i
    obtain ⟨c',cp',cz',_⟩ := positive_circuit_reindex (fun i=>V (I i)) c cp cz bas perm pi
    have hz := eq ▸ cz'
    refine ⟨c' 0,c' 1,cp' 0,cp' 1,fun j=>?_⟩
    have h := congrFun hz j
    rw [awgn_coordinates_two] at h
    exact h
  obtain ⟨r,rp,re⟩ := positive_pair_ratio xp
  have qD k : dot p.val (v (B.D (l k)))=0 := by
    have h := ort (D k) (fun i=>avoid i k) j1
    rw [rew1] at h
    simpa only [V,D,Fin.addCases_right,Fin.addCases_left] using h
  have qY k : dot p.val (y k)=0 := by
    have h := ort (F k) (fun i=>wF i k) j1
    rw [rew1] at h
    simpa only [V,F,Fin.addCases_right] using h
  by_cases pair : B.k j=1
  · exact H.height_eight_secondary_opposed_retained_pair_two_spares_terminal (by omega) pair l li dl cross qD qY σ ss O zz0 zz1 r rp re K0 sp yl
  · have tri : B.k j=2 := by have i0:=B.kpos i;have j0:=B.kpos j;omega
    exact H.height_eight_secondary_opposed_retained_triangle_two_spares_terminal (by omega) tri l li dl cross qD qY σ ss O zz0 zz1 r rp re K0 sp yl

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
