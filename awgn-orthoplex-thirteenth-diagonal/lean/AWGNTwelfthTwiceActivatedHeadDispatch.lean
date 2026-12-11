import AWGNTwelfthTwiceActivatedHeadLine
import AWGNTwelfthHeadSecondGuardOrthogonal
import AWGNTwelfthMixedCircuitCanonicalSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 11000000 in
theorem FirstMixedGuardFamilyPacket.twice_activated_head_dispatch {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I)
    (ii : Function.Injective I) (ni : ∀ u,I u≠i)
    (rank : B.k i+(B.k (I 0)+B.k (I 1))=3)
    (e : Fin B.b) (ed : e≠d) (de : dot (v (B.D d)) (v (B.D e))=0)
    (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (iz : (P.cov i).pk.weight=0) (r₀ : R) (rp₀ : 0<r₀)
    (op₀ : ∀ a,(P.cov i).pk.val a+r₀*v (B.D d) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (z : R0.Ω=0) (opp : PositivePairCancellation R0.x (v (B.D e))) :
    let A := appendReservedOwner (B.activatesOneSites i d) (B.D e)
    let E := joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D e))
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    ∃ (act : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
      (σ : Nat→Nat),StrictSteps σ ∧
      ∃ head : HistoricalCompactOn act P.W0 ω v σ,
        CoordinateIndependent E ∧ (∀ a b,dot (P.W0 a) (E b)=0) ∧
        (∀ u,dot (v (B.D d)) (P.cov (I u)).pk.val=0 ∧ dot (v (B.D e)) (P.cov (I u)).pk.val=0) ∧
        head.twiceActivatedLineOpposition (y:=y) (I:=I) e := by
  intro A E
  let good := fun D=>D∈base
  let C := B.activatesOneSites i d
  let ref := B.activatesOneProbes i d
  let D := B.D e
  have dm : ∀ a,D≠C a :=
    Fin.addCases (motive:=fun a=>D≠C a)
      (fun a=>by simpa only [C,D,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.da e i a)
      (fun _=>by simpa only [C,D,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using (fun eq=>ed (B.di eq)))
  have ort : ∀ a,dot (ref a) (v D)=0 :=
    Fin.addCases (motive:=fun a=>dot (ref a) (v D)=0)
      (fun a=>by simpa only [ref,D,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ e)
      (fun _=>by simpa only [ref,D,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using de)
  have Ei : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (one_row_independent_of_positive _ ep) (fun a _=>ort a)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have dw a : dot (P.W0 a) (v D)=0 := geo.2.1 D (B.dm e) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm e)) a
  have Ew a b : dot (P.W0 a) (E b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (E b)=0)
    (fun b=>by simpa only [E,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun _=>by simpa only [E,joinVectors,Fin.addCases_right] using dw a) b
  have Am a : good (A a) := Fin.addCases (motive:=fun a=>good (A a))
    (fun a=>by simpa only [A,append_reserved_owner_left] using H.mem a)
    (fun _=>by simpa only [A,append_reserved_owner_right] using B.dm e) a
  have Ai : Function.Injective A := append_reserved_owner_injective _ _ H.inj (fun a=>Ne.symm (dm a))
  obtain ⟨r,rp,op⟩ := positive_pair_ratio opp
  obtain ⟨ge,ye⟩ := R0.head_second_guard_orthogonal ni e z r rp op sp yl
  let col := Fin.natAdd (B.k i) (0:Fin 1)
  have gd u : dot (v (B.D d)) (P.cov (I u)).pk.val=0 := by
    obtain ⟨H'⟩ := B.low_one_guard_initial_activation i (I u) (Ne.symm (ni u)) d P iz r₀ rp₀ op₀ K0 sp y yl
    simpa only [col,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using H'.pJ col
  have yd u : dot (v (B.D d)) (y u)=0 := by
    simpa only [col,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using H.pY col u
  obtain ⟨act⟩ := R0.head_absorbs_remaining e ed de ep K0 sp z r rp op
  obtain ⟨σ,ss,⟨head⟩⟩ := act.compactOn_some P.WL Am Ai sp ω v P.iw P.iv
  rcases head.rank_three_twice_activated_line_routes (I:=I) e ss ii ni rank Ei Ew (fun u=>⟨gd u,ge u⟩)
    (fun u=>⟨yd u,ye u⟩) sp yl with ok|rest
  · exact Or.inl ok
  · exact Or.inr ⟨act,σ,ss,head,Ei,Ew,(fun u=>⟨gd u,ge u⟩),rest⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
