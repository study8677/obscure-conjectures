import AWGNTwelfthRankFourOpposedGuardPacket
import AWGNTwoPreparedOneSidedLineFullTargets
import AWGNFullSpanWithOneGuardRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem RankFourOpposedGuardPacket.guard_line_routes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q} {d : Fin B.b}
    (R0 : RankFourOpposedGuardPacket H (fun _=>k) d) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=4) (dp : 0<dot (v (B.D d)) (v (B.D d)))
    (qd : dot (P.cov j).pk.val (v (B.D d))=0)
    (kd : dot (v (B.D d)) (P.cov k).pk.val≤0) (yd : ∀ u,dot (v (B.D d)) (y u)≤0)
    (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let ρ := fun t=>R0.σ t+H.J
    let p := (P.cov k).pk
    let U := fun t=>coordinates (fun a=>Z (ρ t) (B.opposedSites i j a)) (H.α (R0.σ t))
    let V := fun t=>coordinates (fun a=>Z (ρ t) (B.A k a)) (p.α (ρ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (R0.head.p a)) (R0.head.hp t) (U t)
    let T := fun t=>orthogonalResidual (fun a=>P.W (ρ t) (p.p a)) (p.h (ρ t)) (V t)
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
      (((∃ c:R,0<c ∧ R0.Ω=0 ∧ R0.x=(fun a=> -(c*v (B.D d) a)) ∧ (∀ a,RealConverges (fun t=>T t a) 0)) ∨
        (∃ c:R,0<c ∧ p.weight=0 ∧ p.val=(fun a=> -(c*v (B.D d) a)) ∧ (∀ a,RealConverges (fun t=>Q t a) 0))) ∧
      (∀ u a,RealConverges (fun t=>Z (ρ t) (B.F u) a) 0)) := by
  intro ρ p U V Q T
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let C := B.A k
  let D := v (B.D d)
  let E := B.opposedProbes i j (P.cov j).pk.val
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let tail : Fin (B.k k)→Fin (n+6)→R := fun u=>v (C u.succ)
  have tE u e : dot (tail u) (E e)=0 := by
    refine Fin.cases (motive:=fun e=>dot (tail u) (E e)=0) ?_ ?_ e
    · change dot (v (B.A k u.succ)) (P.cov j).pk.val=0
      have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
          B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
          (fun _ : Fin 1=>⟨k,u.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
      simpa only [Fin.addCases_left] using geo.2.1 0 (Fin.castAdd f j)
    · intro e
      refine Fin.addCases (motive:=fun e=>dot (tail u) (E e.succ)=0) ?_ ?_ e
      · intro a
        simpa only [tail,C,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao k i ki u.succ a.succ
      · intro a
        simpa only [tail,C,E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao k j kj u.succ a.succ
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have tW e u : dot (P.W0 e) (tail u)=0 := geom.2.1 _ (B.am k u.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k u.succ)) e
  have Ew a b : dot (P.W0 a) (E b)=0 := H.pW a b
  have DW a : dot (P.W0 a) D=0 := geom.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  have ED a : dot (E a) D=0 := Fin.cases (motive:=fun a=>dot (E a) D=0) qd
    (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) D=0)
      (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
      (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  have TD a : dot (tail a) D=0 := B.ed k a.succ d
  let ref := joinVectors tail (fun _ : Fin 1=>D)
  have ri : CoordinateIndependent ref := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent k) (one_row_independent_of_positive _ dp) (fun a _=>TD a)
  have Wr a b : dot (P.W0 a) (ref b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (ref b)=0)
    (fun b=>by simpa only [ref,joinVectors,Fin.addCases_left,dot_comm (P.W0 a)] using tW a b)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using DW a) b
  have Er a b : dot (E a) (ref b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (ref b)=0)
    (fun b=>by simpa only [ref,joinVectors,Fin.addCases_left,dot_comm (E a)] using tE b a)
    (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using ED a) b
  have span (x : Fin (n+6)→R) (xw : ∀ a,dot (P.W0 a) x=0) (xe : ∀ a,dot (E a) x=0) (xc : ∀ (_ : Fin 1) j,dot (v (C j)) x=0) (xd : dot D x=0) : x=(fun _=>0) :=
    any_orthogonal_three_family_full_span_six (by omega) P.W0 E ref geom.1 H.pInd ri Ew Wr Er x xw xe
      (fun a=>Fin.addCases (motive:=fun a=>dot (ref a) x=0)
        (fun a=>by simpa only [ref,joinVectors,Fin.addCases_left] using xc 0 a.succ)
        (fun _=>by simpa only [ref,joinVectors,Fin.addCases_right] using xd) a)
  have route x xw xe xc xd := full_span_with_one_guard_polar_ray (fun _ : Fin 1=>B.k k) P.W0 E
    (fun _ a=>v (C a)) D dp DW ED (fun _ a=>B.ed k a d) span x xw xe xc xd
  obtain ⟨c,c0,eqx⟩ := route R0.x R0.xW R0.xE R0.xB R0.xD
  have yall u a : dot (v (C a)) (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a))
    (B.l k) (B.lp k) (B.lz k) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am k a))
      (P.iv _ (B.am k a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am k a) (B.fm u) (Ne.symm (B.fa u k a)))) a
  obtain ⟨e,e0,eqk⟩ := route p.val p.Wval (fun a=>H.pOther a k ki kj) (fun _=>p.Aval) kd
  have fy u := route (y u) (fun a=>geom.2.2 _ (B.fm u) _ (yl u) a) (fun a=>H.pY a u) (fun _=>yall u) (yd u)
  let cf := fun u=>Classical.choose (fy u)
  have cf0 u : cf u≤0 := (Classical.choose_spec (fy u)).1
  have cfe u : y u=(fun a=>cf u*D a) := (Classical.choose_spec (fy u)).2
  have ca a b : C a≠A b := by
    refine Fin.addCases (motive:=fun b=>C a≠A b) ?_ ?_ b
    · intro b;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.dis k i ki a b
    · intro b;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.dis k j kj a b
  let pc := p.rebase ρ rs
  let PQ := pc.asPrepared (fun t=>sp (ρ t))
  have res := two_prepared_one_sided_line_full_targets (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good
    (fun t=>s (ρ t)) K P.S (fun t=>sp (ρ t)) A C B.F (B.am k) B.fm ca H.fdis (fun a=>B.fa a k)
    (fun t=>H.α (R0.σ t)) pc.α (fun t u=>le_of_lt (pc.ap t u)) pc.am R0.head PQ
    R0.x p.val y R0.Ω p.weight D dp c e cf c0 e0 cf0 eqx eqk cfe R0.mass p.mass
    (fun t a b ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (ρ t) _ _ (B.fm a) (B.fm b) (fun h=>ne (B.fi h)))
    R0.wL pc.weightL R0.xL pc.valL (fun a b=>Lρ _ _ (yl a b))
  rcases res with out|⟨br,yl0⟩
  · exact Or.inl ⟨⟨ρ,rs,_,_,A,C,by omega,by omega,H.mem,B.am k,ca,H.fdis,(fun i=>B.fa i k),
      (fun t=>H.α (R0.σ t)),pc.α,(fun t u=>le_of_lt (H.pos (R0.σ t) u)),(fun t u=>le_of_lt (pc.ap t u)),
      (fun t=>H.mass (R0.σ t)),pc.am,(by simpa only [Nat.add_comm 2 f] using out)⟩⟩
  · apply Or.inr
    refine ⟨?_,yl0⟩
    rcases br with ⟨wz,cp,h⟩|⟨wz,ep,h⟩
    · exact Or.inl ⟨-c,by grind only,wz,by rw [eqx];funext a;grind only,h⟩
    · exact Or.inr ⟨-e,by grind only,wz,by rw [eqk];funext a;grind only,h⟩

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
