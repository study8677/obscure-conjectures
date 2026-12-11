import AWGNFourteenthSomeGuardsHigherSecondaryTriangleSpare
import AWGNFourteenthSomeGuardsHigherSecondaryTriangleTriple
import AWGNThreeRayPositiveCircuit
import AWGNFourteenthHeightEightSomeGuardsCompactRemaining
import AWGNFourteenthSomeGuardsHigherSecondarySpare
import AWGNFourteenthSomeGuardsHigherSecondaryTriple
import AWGNFourteenthSomeGuardsHigherHeadAbsorbsLast
import AWGNFourteenthSomeGuardsHigherRetainedAbsorbsLast

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 30000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_guards_activated_then_one_spare_complete {m n f h zc : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin zc→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin B.b) (ij : i≠j)
    (dl : ∀ k,d k≠l) (cross : ∀ k,dot (v (B.D (d k))) (v (B.D l))=0)
    (rank : B.k i+B.k j+zc=5) (zc2 : 2≤zc) (iz : (P.cov i).pk.weight=0)
    (r : Fin zc→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let spare : Fin 1→Fin B.b := fun _=>l
  have si : Function.Injective spare := fun _ _ _=>Subsingleton.elim _ _
  obtain ⟨σ,ss,O,res⟩ := H.height_eight_compact_remaining_guards (r:=2) (by omega) rfl spare si (fun k _=>dl k)
    (fun k _=>cross k) sp yl
  dsimp only at res
  rcases res with done|⟨_rel,a,I,c,lo,hi,Ii,I0,cp,cz,bas,other,_full⟩
  · exact Or.inl done
  let p := (P.cov j).pk
  let Q : Fin 2→Fin (n+7)→R := Fin.cases O.val (fun _ : Fin 1=>p.val)
  let Ω : Fin 2→R := Fin.cases O.weight (fun _ : Fin 1=>p.weight)
  let cst : 2+(f+1)=2+(1+f) := by omega
  let J : Fin (a+1)→Fin (2+(f+1)) := fun i=>Fin.cast cst.symm (I i)
  have Ji : Function.Injective J := fun _ _ h=>Ii (Fin.ext (congrArg (fun z : Fin (2+(f+1))=>z.val) h))
  have back k : Fin.cast cst (Fin.cast cst.symm k)=k := Fin.ext rfl
  have go k : Fin.cast cst.symm (Fin.cast cst k)=k := Fin.ext rfl
  have rr {X : Type} (Q : Fin 2→X) (G : X) (Y : Fin f→X) (k : Fin (2+(f+1))) :
      Fin.addCases (motive:=fun _=>X) Q (Fin.cases G Y) k=
      Fin.addCases (motive:=fun _=>X) Q (Fin.addCases (motive:=fun _=>X) (fun _ : Fin 1=>G) Y) (Fin.cast cst k) := by
    refine Fin.addCases (motive:=fun k=>Fin.addCases (motive:=fun _=>X) Q (Fin.cases G Y) k=
      Fin.addCases (motive:=fun _=>X) Q (Fin.addCases (motive:=fun _=>X) (fun _ : Fin 1=>G) Y) (Fin.cast cst k)) ?_ ?_ k
    · intro i
      rw [show Fin.cast cst (Fin.castAdd (f+1) i)=Fin.castAdd (1+f) i from Fin.ext rfl]
      simp only [Fin.addCases_left]
    · intro j
      refine Fin.cases (motive:=fun j=>Fin.addCases (motive:=fun _=>X) Q (Fin.cases G Y) (Fin.natAdd 2 j)=
        Fin.addCases (motive:=fun _=>X) Q (Fin.addCases (motive:=fun _=>X) (fun _ : Fin 1=>G) Y) (Fin.cast cst (Fin.natAdd 2 j))) ?_ ?_ j
      · rw [show Fin.cast cst (Fin.natAdd 2 (0:Fin (f+1)))=Fin.natAdd 2 (Fin.castAdd f (0:Fin 1)) from Fin.ext rfl]
        simp only [Fin.addCases_right,Fin.addCases_left,Fin.cases_zero]
      · intro j
        rw [show Fin.cast cst (Fin.natAdd 2 j.succ)=Fin.natAdd 2 (Fin.natAdd 1 j) from Fin.ext (by simp;omega)]
        simp only [Fin.addCases_right,Fin.cases_succ]
  have allF : ∀ k,Fin.cast cst (J k)=I k := fun k=>back (I k)
  have cz' : coordinates (fun i=>Fin.addCases (motive:=fun _=>Fin (n+7)→R) Q (Fin.cases (v (B.D l)) y) (J i)) c=(fun _=>0) := by
    simpa only [rr,allF,Q,spare,p] using cz
  have bas' j : CoordinateIndependent (fun i=>Fin.addCases (motive:=fun _=>Fin (n+7)→R) Q
      (Fin.cases (v (B.D l)) y) (J (omitFamilyIndex j i))) := by
    simpa only [rr,allF,Q,spare,p] using bas j
  have wt k : Fin.addCases (motive:=fun _=>R) Ω (Fin.cases (motive:=fun _=>R) 0 (fun _ : Fin f=>(1:R))) (J k)=0 := by
    simpa only [rr,allF,Ω,p] using I0 k
  have oth k (out : ∀ i,J i≠k) i :
      dot (Fin.addCases (motive:=fun _=>Fin (n+7)→R) Q (Fin.cases (v (B.D l)) y) (J i))
        (Fin.addCases (motive:=fun _=>Fin (n+7)→R) Q (Fin.cases (v (B.D l)) y) k)=0 := by
    have ne i : I i≠Fin.cast cst k := fun e=>out i (by change Fin.cast cst.symm (I i)=k;rw [e,go])
    simpa only [rr,allF,Q,spare,p] using other _ ne i
  let site : Fin 3→Fin (2+(f+1)) := fun i=>⟨i.val,by have t:=i.isLt;omega⟩
  let weights : Fin (2+(f+1))→R := Fin.addCases Ω (Fin.cases 0 (fun _ : Fin f=>1))
  have hit (u : Fin (2+(f+1))) (uz : weights u=0) : ∃ j,site j=u := by
    revert uz
    refine Fin.addCases (motive:=fun u=>weights u=0→∃ j,site j=u) ?_ ?_ u
    · intro j _
      exact ⟨j.castSucc,Fin.ext rfl⟩
    · intro j
      refine Fin.cases (motive:=fun j=>weights (Fin.natAdd 2 j)=0→∃ l,site l=Fin.natAdd 2 j) ?_ ?_ j
      · intro _
        exact ⟨2,Fin.ext rfl⟩
      · intro j e
        have E : (1:R)=0 := by simpa only [weights,Fin.addCases_right,Fin.cases_succ] using e
        grind only
  let lab i := Classical.choose (hit (J i) (wt i))
  have labEq i : site (lab i)=J i := Classical.choose_spec (hit (J i) (wt i))
  have labI : Function.Injective lab := fun i j e=>Ji ((labEq i).symm.trans ((congrArg site e).trans (labEq j)))
  have cap := fin_injective_length_le lab labI
  have hi' : a≤2 := by omega
  let V := Fin.lastCases (motive:=fun _=>Fin (n+7)→R) (v (B.D l)) Q
  let g := Fin.lastCases (motive:=fun _=>R) 0 Ω
  have z0 : V 0=O.val := rfl
  have z1 : V 1=p.val := rfl
  have z2 : V 2=v (B.D l) := rfl
  have r4 : B.k i+B.k j+zc=5 := rank
  rcases three_ray_positive_circuit Ω Q (v (B.D l)) y J c lo hi' Ji cp wt cz' bas' oth with
    ⟨b,e,ne,support⟩|⟨gz,_fz,tri,bi⟩
  · rcases plane_pair_support_explicit V g y b e ne support with
      ⟨hz,kz,cancel,_,_⟩|⟨hz,_dz,cancel,_,_⟩|⟨kz,_dz,cancel,_,_⟩
    · have t : PositivePairCancellation (V 0) (V 1) := cancel
      rw [z0,z1] at t
      obtain ⟨c,cp,re⟩ := positive_pair_ratio t
      by_cases pair : B.k j=1
      · exact Or.inr (Or.inr (H.higher_secondary_with_retained_pair_and_spare_terminal r4 pair l dl cross σ ss O hz kz c cp re K0 sp yl))
      · have ti : B.k j=2 := by have ip:=B.kpos i;have jp:=B.kpos j;omega
        exact Or.inr (Or.inr (H.higher_secondary_with_retained_triangle_and_spare_terminal r4 ti l dl cross σ ss O hz kz c cp re K0 sp yl))
    · have t : PositivePairCancellation (V 0) (V 2) := cancel
      rw [z0,z2] at t
      obtain ⟨c,cp,re⟩ := positive_pair_ratio t
      rcases H.higher_head_absorbs_last_guard_then_final_line l dl cross r4 σ ss O hz c cp re K0 sp yl with two|one
      · exact Or.inr (Or.inl two)
      · exact Or.inr (Or.inr one)
    · have t : PositivePairCancellation (V 1) (V 2) := cancel
      rw [z1,z2] at t
      obtain ⟨c,cp,re⟩ := positive_pair_ratio t
      rcases H.higher_retained_absorbs_last_disjoint l ij dl cross r4 iz kz r rp relA c cp re K0 sp yl with two|one
      · exact Or.inr (Or.inl two)
      · exact Or.inr (Or.inr one)
  · have e : (fun a : Fin 2=>V a.succ)=Fin.cases (motive:=fun _=>Fin (n+7)→R) p.val (fun _ : Fin 1=>v (B.D l)) := by
      have all : ∀ a : Fin 2,a=0 ∨ a=1 := by decide
      funext a
      rcases all a with rfl|rfl
      · exact z1
      · exact z2
    have t : PositiveTripleCancellation (V 0) (V 1) (V 2) := tri
    rw [z0,z1,z2] at t
    obtain ⟨a,b,c,ap,bp,cp,re⟩ := t
    have rb : 0<b/a := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
    have rc : 0<c/a := (dual_positive_quantities_nonzero _ _ cp ap).2.2.2
    have rel u : O.val u+(b/a)*p.val u+(c/a)*v (B.D l) u=0 := by
      have rr := awgn_normalize_quad a b c 0 (O.val u) (p.val u) (v (B.D l) u) 0 ap
        (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using re u)
      simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using rr
    by_cases pair : B.k j=1
    · exact Or.inr (Or.inr (H.higher_secondary_positive_with_retained_pair_terminal r4 pair l dl cross σ ss O
        (gz 0) (gz 1) (b/a) rb (c/a) rc rel (e ▸ bi) K0 sp yl))
    · have ti : B.k j=2 := by have ip:=B.kpos i;have jp:=B.kpos j;omega
      exact Or.inr (Or.inr (H.higher_secondary_positive_with_retained_triangle_terminal r4 ti l dl cross σ ss O
        (gz 0) (gz 1) (b/a) (c/a) rb rc rel (e ▸ bi) K0 sp yl))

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
