import AWGNTwelfthRankThreeOpposedFullGuardTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 18000000 in
theorem RankThreeOpposedTwoGuardPacket.full_or_proper_guard_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistory H) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r₀ : R) (r₀p : 0<r₀) (old : (P.cov i).pk.val=(fun a=> -(r₀*(P.cov j).pk.val a))) :
    let D := fun a : Fin 2=>v (B.D (Fin.cast hb.symm a))
    let L : Fin (2+f)→Fin (n+6)→R := Fin.addCases (m:=2) (Fin.cases R0.x (fun _ : Fin 1=>(P.cov k).pk.val)) y
    let w : Fin (2+f)→R := Fin.addCases (m:=2) (Fin.cases R0.Ω (fun _ : Fin 1=>(P.cov k).pk.weight)) (fun _=>1)
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) ∨
    ((∃ (b : Fin (2+f)) (a a' : Fin 2) (c : R),a≠a' ∧ dot (D a) (D a')=0 ∧ 0<c ∧ w b=0 ∧
      L b=(fun u=> -(c*D a u)) ∧ (∀ j,j≠b→0<w j ∧ dot (D a) (L j)=0)) ∨
    ∃ (b e : Fin (2+f)) (a a' : Fin 2) (c c' : R),b≠e ∧ a≠a' ∧ dot (D a) (D a')=0 ∧
      0<c ∧ 0<c' ∧ w b=0 ∧ w e=0 ∧ L b=(fun u=> -(c*D a u)) ∧
        L e=(fun u=> -(c'*D a' u)) ∧ (∀ j,j≠b→j≠e→0<w j ∧ L j=(fun _=>0))) := by
  intro D L w
  rcases R0.guard_plane_routes ki kj rank hb qd sp yl with exactEdges|⟨c,c0,rep,sep,cp,one|two⟩
  · exact Or.inl exactEdges
  · obtain ⟨b,bz,wp,other⟩ := one
    rcases two_guard_positive_support_full_or_one D (c b) (c0 b) (cp b bz) (sep b) with full|⟨a,a',ne,ap,_,orth,dir⟩
    · exact Or.inr (Or.inl (R0.full_guard_support_finishes oldG ki kj rank hb qd K0 sp yl iz jz r₀ r₀p old c b bz wp full rep other))
    · exact Or.inr (Or.inr (Or.inl ⟨b,a,a',c b a,ne,orth,ap,bz,(rep b).trans dir,fun j ne=>⟨wp j ne,other j ne a ap⟩⟩))
  · obtain ⟨b,e,ne,bz,ez,orth,dis,rest⟩ := two
    obtain ⟨a,a',ne',orth',ap,bp,_,_,r,s⟩ :=
      disjoint_two_guard_supports_choose_singletons D (c b) (c e) (c0 b) (c0 e) (cp b bz) (cp e ez) dis orth
    exact Or.inr (Or.inr (Or.inr ⟨b,e,a,a',c b a,c e a',ne,ne',orth',ap,bp,bz,ez,(rep b).trans r,(rep e).trans s,rest⟩))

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
