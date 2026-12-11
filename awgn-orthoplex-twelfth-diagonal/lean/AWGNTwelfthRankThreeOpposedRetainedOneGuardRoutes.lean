import AWGNTwelfthRankThreeOpposedRetainedOneGuardPacket
import AWGNTwelfthRankThreeOpposedUnchangedGuardLines
import AWGNHistoricalCompactAgainstPreparedOnGuardLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 2800000 in
theorem RankThreeRetainedAfterOneGuardPacket.line_routes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    {R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)} {d : Fin B.b}
    (H1 : RankThreeRetainedAfterOneGuardPacket R0 d) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (sp : ∀ t,0<s t)
    (e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d))) (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (kd : dot (v (B.D d)) R0.x=0) (yd : ∀ u,dot (v (B.D d)) (y u)=0)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (old : (P.cov i).pk.val=(fun u=> -(r*(P.cov j).pk.val u))) :
    let τ := fun t=>R0.σ (H1.act.σ (H1.σ t))+H.J
    let A : Fin ((B.k k+1)+1)→CentroidBlock m := Fin.addCases (B.A k) (fun _ : Fin 1=>B.D d)
    let α := fun t=>H1.act.θ (H1.σ t)
    let β := fun t=>H.α (R0.σ (H1.act.σ (H1.σ t)))
    let U := fun t=>coordinates (fun a=>Z (τ t) (A a)) (α t)
    let V := fun t=>coordinates (fun a=>Z (τ t) (B.opposedSites i j a)) (β t)
    let Q := fun t=>orthogonalResidual (fun a=>P.W (τ t) (H1.compact.block.p a)) (H1.compact.block.hp t) (U t)
    let T := fun t=>orthogonalResidual (fun a=>P.W (τ t) (R0.head.p a)) (R0.head.hp (H1.act.σ (H1.σ t))) (V t)
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    (((H1.compact.weight=0 ∧ (∃ c:R,0<c ∧ H1.compact.val=(fun u=> -(c*v (B.D e) u))) ∧
          (∀ u,RealConverges (fun t=>T t u) 0)) ∨
      (R0.Ω=0 ∧ (∃ c:R,0<c ∧ R0.x=(fun u=> -(c*v (B.D e) u))) ∧
          (∀ u,RealConverges (fun t=>Q t u) 0))) ∧
      ∀ i j,RealConverges (fun t=>Z (τ t) (B.F i) j) 0) := by
  intro τ A α β U V Q T
  let ρ := fun t=>R0.σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  have ts : StrictSteps τ := strict_steps_compose_sequences ρ _ rs
    (strict_steps_compose_sequences H1.act.σ H1.σ H1.act.ss H1.ss)
  let good := fun D=>D∈base
  let S := fun t=>sp (ρ t)
  let Lρ := fun (K : Nat→R) (a : R) (H : RealConverges K a)=>limit_along_strict_steps K a H ρ rs
  obtain ⟨cx,cx0,xp⟩ := H.first_retained_guard_compact_remaining_line ki kj rank hb qd yl d e de ort dp sp
    H1.compact iz jz r rp old ts
  obtain ⟨kc,_,fc⟩ := R0.unchanged_rows_remaining_line ki kj rank hb qd yl d e de ort dp
  obtain ⟨cy,cy0,yp⟩ := kc kd
  let cf := fun u=>Classical.choose (fc u (yd u))
  have cf0 u := (Classical.choose_spec (fc u (yd u))).1
  have cfe u := (Classical.choose_spec (fc u (yd u))).2
  have ag a : good (A a) := Fin.addCases (motive:=fun a=>good (A a))
    (fun a=>by simpa only [A,Fin.addCases_left] using B.am k a)
    (fun a=>by simpa only [A,Fin.addCases_right] using B.dm d) a
  have sep D (da : ∀ u,D≠B.A k u) (dd : D≠B.D d) u : D≠A u :=
    Fin.addCases (motive:=fun u=>D≠A u) (fun a=>by simpa only [A,Fin.addCases_left] using da a)
      (fun _=>by simpa only [A,Fin.addCases_right] using dd) u
  have ca a u : B.opposedSites i j a≠A u :=
    Fin.addCases (motive:=fun a=>B.opposedSites i j a≠A u)
      (fun (l : Fin (B.k i+1))=>by
        simpa only [TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using
          (sep (B.A i l) (B.dis i k (Ne.symm ki) l) (Ne.symm (B.da d i l)) u))
      (fun (l : Fin (B.k j+1))=>by
        simpa only [TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using
          (sep (B.A j l) (B.dis j k (Ne.symm kj) l) (Ne.symm (B.da d j l)) u)) a
  have fa a := sep _ (B.fa a k) (Ne.symm (B.df d a))
  have scan := H1.compact.against_prepared_one_guard_line H1.ss S (B.opposedSites i j) B.F H.mem B.fm ca fa
    H.fdis (fun t=>H.α (R0.σ t)) (fun t a=>le_of_lt (H.pos (R0.σ t) a)) (fun t=>H.mass (R0.σ t))
    R0.head R0.x y R0.Ω (v (B.D e)) ep
    cx cy cf cx0 cy0 cf0 xp yp cfe R0.mass
    (fun t a b ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (B.fm a) (B.fm b) (fun e=>ne (B.fi e)))
    R0.wL R0.xL (fun a b=>Lρ _ _ (yl a b))
  rcases scan with win|⟨next,finite⟩
  · exact Or.inl ⟨⟨τ,ts,_,_,A,B.opposedSites i j,by omega,by omega,ag,H.mem,ca,fa,H.fdis,
      α,β,(fun t a=>le_of_lt (H1.act.tp (H1.σ t) a)),(fun t a=>le_of_lt (H.pos (R0.σ (H1.act.σ (H1.σ t))) a)),
      (fun t=>H1.act.tm (H1.σ t)),(fun t=>H.mass (R0.σ (H1.act.σ (H1.σ t)))),by simpa only [Nat.add_comm 2 f] using win⟩⟩
  · refine Or.inr ⟨?_,finite⟩
    rcases next with ⟨wz,cx',zero⟩|⟨wz,cy',zero⟩
    · have E : H1.compact.val=(fun u=> -((-cx)*v (B.D e) u)) := by rw [xp];funext u;grind only
      exact Or.inl ⟨wz,⟨-cx,by grind only,E⟩,zero⟩
    · have E : R0.x=(fun u=> -((-cy)*v (B.D e) u)) := by rw [yp];funext u;grind only
      exact Or.inr ⟨wz,⟨-cy,by grind only,E⟩,zero⟩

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
