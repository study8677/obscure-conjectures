import AWGNTwelfthOpposedLoneGuardPlane
import AWGNThreeRayPlaneCircuit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem RankThreeOpposedTwoGuardPacket.opposed_lone_guard_canonical {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (d : Fin B.b)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) : 
    let p := (P.cov k).pk
    let z := Fin.lastCases (motive:=fun _=>Fin (n+6)→R) (v (B.D d))
      (Fin.cases R0.x (fun _ : Fin 1=>p.val))
    let g := Fin.lastCases (motive:=fun _=>R) 0
      (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight))
    Nonempty (ThreeGroupSizedSubtargetWitness (fun D=>D∈base) Z B.F (f+1)) ∨
    (∃ b e : Fin 3, b≠e ∧ g b=0 ∧ g e=0 ∧ PositivePairCancellation (z b) (z e) ∧
      (∀ j,j≠b→j≠e→dot (z b) (z j)=0 ∧ dot (z e) (z j)=0) ∧
      (∀ j,dot (z b) (y j)=0 ∧ dot (z e) (y j)=0)) ∨
    (R0.Ω=0 ∧ p.weight=0 ∧ (∀ a,y a=(fun _=>0)) ∧
      PositiveTripleCancellation R0.x p.val (v (B.D d)) ∧
      CoordinateIndependent (Fin.cases (motive:=fun _=>Fin (n+6)→R) p.val (fun _ : Fin 1=>v (B.D d)))) := by
  intro p z g
  rcases R0.opposed_lone_guard_plane ki kj rank d qd sp yl with win|⟨_rel,a,J,c,lo,hi,Ji,Jz,cp,cz,bas,other,full⟩
  · exact Or.inl win
  · have cs := three_ray_plane_circuit (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight))
      (Fin.cases (motive:=fun _=>Fin (n+6)→R) R0.x (fun _ : Fin 1=>p.val)) (v (B.D d)) y _ J c lo hi Ji cp Jz cz bas other full
    rcases cs with pair|⟨gz,fz,tri,bi⟩
    · exact Or.inr (Or.inl pair)
    · have z0 : z 0=R0.x := rfl
      have z1 : z 1=p.val := rfl
      have z2 : z 2=v (B.D d) := rfl
      have e : (fun a : Fin 2=>z a.succ)=
          Fin.cases (motive:=fun _=>Fin (n+6)→R) p.val (fun _ : Fin 1=>v (B.D d)) := by
        have all : ∀ a : Fin 2,a=0 ∨ a=1 := by decide
        funext a
        rcases all a with rfl|rfl
        · change z 1=p.val;exact z1
        · change z 2=v (B.D d);exact z2
      exact Or.inr (Or.inr ⟨gz 0,gz 1,fun j=>(fz j).1,by change PositiveTripleCancellation (z 0) (z 1) (z 2) at tri; simpa only [z0,z1,z2] using tri,e ▸ bi⟩)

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
