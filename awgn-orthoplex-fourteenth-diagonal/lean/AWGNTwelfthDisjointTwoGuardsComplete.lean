import AWGNTwelfthDisjointHeadRetainedClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 10000000 in
theorem TenthLowFamilyLabelsSixResidual.mixed_disjoint_guards_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (rk : (B.k i+B.k j)+B.k k=3) (d e : Fin B.b) (de : d≠e)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r q : R) (rp : 0<r) (qp : 0<q)
    (op : ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0)
    (oq : ∀ a,(P.cov j).pk.val a+q*v (B.D e) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) :
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  rcases B.mixed_disjoint_guard_tail_dispatch P i j k ij ik jk rk d e de y yl iz jz r q rp qp op oq K0 sp with
    done|stable|⟨A,C,time,σ,ss,PA,PC,sep,ort,yz,kz,route⟩
  · exact Or.inl done
  · exact Or.inr stable
  rcases route with ⟨az,op',cp,cz⟩|⟨cz,op',ap,az⟩
  · exact Or.inr (B.mixed_disjoint_left_head_retained_closes P i j k ik jk rk d e de
      y yl iz jz r q rp qp op oq K0 sp A C time sep ort σ ss PA PC az kz op' cp cz yz)
  · let C' := C.withExactScheduleSix A.σ time
    have t a : A.σ a=C'.σ a := rfl
    let A' := A.withExactScheduleSix C'.σ t
    let pa : HistoricalCompactOn A' P.W0 ω v σ := PA
    have rr : (B.k j+B.k i)+B.k k=3 := by simpa only [Nat.add_comm (B.k i) (B.k j)] using rk
    exact Or.inr (B.mixed_disjoint_left_head_retained_closes P j i k jk ik rr e d (Ne.symm de)
      y yl jz iz q r qp rp oq op K0 sp C' A t (fun a b=>Ne.symm (sep b a))
      (fun a b=>(dot_comm _ _).trans (ort b a)) σ ss PC pa cz kz op' ap az yz)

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
