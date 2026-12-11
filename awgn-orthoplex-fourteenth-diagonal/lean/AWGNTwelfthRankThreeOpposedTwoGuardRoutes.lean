import AWGNTwelfthRankThreeOpposedGuardCone
import AWGNTwoPreparedTwoGuardPolarRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem RankThreeOpposedTwoGuardPacket.guard_plane_routes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let _ρ := fun t=>R0.σ t+H.J
    let p := (P.cov k).pk
    let D := fun a : Fin 2=>v (B.D (Fin.cast hb.symm a))
    let L : Fin (2+f)→Fin (n+6)→R := Fin.addCases (m:=2) (Fin.cases R0.x (fun _ : Fin 1=>p.val)) y
    let w : Fin (2+f)→R := Fin.addCases (m:=2) (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight)) (fun _=>1)
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    ∃ c : Fin (2+f)→Fin 2→R,(∀ i j,0≤c i j) ∧ (∀ i,L i=(fun j=> -(coordinates D (c i) j))) ∧
      (∀ i a b,c i a=0→0<c i b→dot (D a) (D b)=0) ∧ (∀ i,w i=0→∃ a,0<c i a) ∧
      ((∃ b,w b=0 ∧ (∀ j,j≠b→0<w j) ∧ (∀ j,j≠b→∀ a,0<c b a→dot (D a) (L j)=0)) ∨
        ∃ b e,b≠e ∧ w b=0 ∧ w e=0 ∧ dot (D 0) (D 1)=0 ∧
          (∀ a,0<c b a→c e a=0) ∧ (∀ i,i≠b→i≠e→0<w i ∧ L i=(fun _=>0))) := by
  intro ρ p D L w
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let C := B.A k
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  let inv := fun (t : Nat) (a : Fin B.b)=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D a)) 0
  have iw a : RealConverges (fun t=>inv t a) 0 := B.dz a ▸ P.iw _ (B.dm a)
  have yd a u : dot (v (B.D a)) (y u)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (B.D a)) (fun t=>Z t (B.F u))
      (fun t=>inv t a) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _)) (iw a)
      (P.iv _ (B.dm a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm a) (B.fm u) (B.df a u))
  let U := fun t=>coordinates (fun b=>Z t (C b)) (p.α t)
  let Q := fun t=>orthogonalResidual (fun a=>P.W t (p.p a)) (p.h t) (U t)
  let W := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  have kd a : dot (v (B.D a)) p.val≤0 := by
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive _ Q (fun t=>Z t (B.D a)) W (fun t=>inv t a)
      K p.weight 0 p.val (v (B.D a)) (covering_simplex_external_relative p _ (B.dm a) (B.da a k))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      p.weightL (iw a) (by rw [AwgnFieldToolkit.mul_zero]) p.valL (P.iv _ (B.dm a))
  have di : CoordinateIndependent D := independent_rows_cast hb.symm _ B.dd
  have dp a : 0<dot (D a) (D a) := by
    classical
    have H0 := AwgnFieldProjection.dot_self_nonneg (D a)
    apply Classical.byContradiction
    intro no
    have Z0 := AwgnFieldProjection.dot_self_eq_zero (D a) (by grind only)
    let c : Fin 2→R := fun j=>if j=a then 1 else 0
    have zero l : coordinates D c l=0 := by
      change finSum (fun j=>c j*D j l)=0
      have e : (fun j=>c j*D j l)=(fun _=>0) := by
        funext j
        by_cases h : j=a
        · subst j;rw [Z0 l,AwgnFieldToolkit.mul_zero]
        · simp only [c,h,ite_false,AwgnFieldToolkit.zero_mul]
      rw [e,AwgnFieldProjection.finSum_zero]
    have F := di c zero a
    simp only [c,ite_true] at F
    grind only
  have yall u a : dot (v (C a)) (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a))
    (B.l k) (B.lp k) (B.lz k) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am k a))
      (P.iv _ (B.am k a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am k a) (B.fm u) (Ne.symm (B.fa u k a)))) a
  let route := H.guard_plane_cone ki kj rank hb qd yl
  have pL u a : dot (D a) (L u)≤0 := by
    refine Fin.addCases (motive:=fun u=>dot (D a) (L u)≤0) ?_ ?_ u
    · intro u
      refine Fin.cases (motive:=fun u=>dot (D a) (L (Fin.castAdd f u))≤0) ?_ ?_ u
      · exact R0.xD (Fin.cast hb.symm a)
      · intro u;simpa only [L,D,Fin.addCases_left,Fin.cases_succ] using kd (Fin.cast hb.symm a)
    · intro u;simpa only [D,L,Fin.addCases_right] using yd (Fin.cast hb.symm a) u
  have fam u : ∃ c : Fin 2→R,(∀ a,0≤c a) ∧ L u=(fun b=> -(coordinates D c b)) ∧
      (∀ a b,c a=0→0<c b→dot (D a) (D b)=0) := by
    refine Fin.addCases (motive:=fun u=>∃ c : Fin 2→R,(∀ a,0≤c a) ∧ L u=(fun b=> -(coordinates D c b)) ∧
      (∀ a b,c a=0→0<c b→dot (D a) (D b)=0)) ?_ ?_ u
    · intro u
      refine Fin.cases (motive:=fun u=>∃ c : Fin 2→R,(∀ a,0≤c a) ∧ L (Fin.castAdd f u)=(fun b=> -(coordinates D c b)) ∧
        (∀ a b,c a=0→0<c b→dot (D a) (D b)=0)) ?_ ?_ u
      · exact route R0.x R0.xW R0.xE (R0.xB 0) R0.xD
      · intro _
        simpa only [L,D,Fin.addCases_left,Fin.cases_succ] using route p.val p.Wval (fun a=>H.pOther a k ki kj) p.Aval kd
    · intro u
      simpa only [L,Fin.addCases_right] using route (y u) (fun a=>geom.2.2 _ (B.fm u) _ (yl u) a)
        (fun a=>H.pY a u) (yall u) (fun a=>yd a u)
  have ca a b : C a≠A b := by
    refine Fin.addCases (motive:=fun b=>C a≠A b) ?_ ?_ b
    · intro b;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.dis k i ki a b
    · intro b;simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.dis k j kj a b
  let pc := p.rebase ρ rs
  let PQ := pc.asPrepared (fun t=>sp (ρ t))
  have res := two_prepared_two_guard_polar_routes (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good
    (fun t=>s (ρ t)) K P.S (fun t=>sp (ρ t)) A C B.F (B.am k) B.fm ca H.fdis (fun a=>B.fa a k)
    (fun t=>H.α (R0.σ t)) pc.α (fun t u=>le_of_lt (pc.ap t u)) pc.am R0.head PQ
    R0.x p.val y R0.Ω p.weight D di dp R0.mass p.mass
    (fun t a b ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (ρ t) _ _ (B.fm a) (B.fm b) (fun h=>ne (B.fi h)))
    R0.wL pc.weightL R0.xL pc.valL (fun a b=>Lρ _ _ (yl a b)) pL fam
  rcases res with out|candidate
  · exact Or.inl ⟨⟨ρ,rs,_,_,A,C,by omega,by omega,H.mem,B.am k,ca,H.fdis,(fun i=>B.fa i k),
      (fun t=>H.α (R0.σ t)),pc.α,(fun t u=>le_of_lt (H.pos (R0.σ t) u)),(fun t u=>le_of_lt (pc.ap t u)),
      (fun t=>H.mass (R0.σ t)),pc.am,(by simpa only [Nat.add_comm 2 f] using out)⟩⟩
  · exact Or.inr candidate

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
