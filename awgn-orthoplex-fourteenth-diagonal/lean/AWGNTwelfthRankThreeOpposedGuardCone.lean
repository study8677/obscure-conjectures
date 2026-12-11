import AWGNTwelfthRankThreeOpposedTwoGuardPacket
import AWGNEighthRegularSpanningSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem TenthOpposedInitialBlendSixResidual.guard_plane_cone {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} (H : TenthOpposedInitialBlendSixResidual B i j P y) {k : Fin B.q}
    (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    ∀ x : Fin (n+6)→R,(∀ u,dot (P.W0 u) x=0) →
      (∀ u,dot (B.opposedProbes i j (P.cov j).pk.val u) x=0) →
      (∀ u,dot (v (B.A k u)) x=0) →
      (∀ a,dot (v (B.D a)) x≤0) →
      ∃ c : Fin 2→R,(∀ a,0≤c a) ∧
        x=(fun j=> -(coordinates (fun a=>v (B.D (Fin.cast hb.symm a))) c j)) ∧
        (∀ a b,c a=0→0<c b→dot (v (B.D (Fin.cast hb.symm a))) (v (B.D (Fin.cast hb.symm b)))=0) := by
  intro x xw xe xt pol
  let good := fun D=>D∈base
  let C := B.A k
  let E := B.opposedProbes i j (P.cov j).pk.val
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
  let N := joinVectors E tail
  have Ni : CoordinateIndependent N := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (B.tail_independent k) (fun j a=>(dot_comm _ _).trans (tE a j))
  have Nw u a : dot (P.W0 u) (N a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 u) (N a)=0)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using Ew u a)
    (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using tW u a) a
  let eq : n+4=n+((B.k i+B.k j+1)+B.k k) := by omega
  let Head := joinVectors P.W0 N
  let G := fun u : Fin (n+4)=>Head (Fin.cast eq u)
  have Gi : CoordinateIndependent G := independent_rows_cast eq _
    (AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 Ni Nw)
  let D := fun a : Fin 2=>v (B.D (Fin.cast hb.symm a))
  have Di : CoordinateIndependent D := independent_rows_cast hb.symm _ B.dd
  have against (z : Fin (n+6)→R) (zw : ∀ u,dot (P.W0 u) z=0)
      (ze : ∀ u,dot (E u) z=0) (zt : ∀ u,dot (tail u) z=0) u : dot (G u) z=0 := by
    change dot (Head (Fin.cast eq u)) z=0
    refine Fin.addCases (motive:=fun j=>dot (Head j) z=0)
      (fun j=>by simpa only [Head,joinVectors,Fin.addCases_left] using zw j) ?_ (Fin.cast eq u)
    intro a
    refine Fin.addCases (motive:=fun j=>dot (Head (Fin.natAdd n j)) z=0)
      (fun j=>by simpa only [Head,N,joinVectors,Fin.addCases_right,Fin.addCases_left] using ze j)
      (fun j=>by simpa only [Head,N,joinVectors,Fin.addCases_right] using zt j) a
  have Dn a b : dot (G a) (D b)=0 := by
    let d := Fin.cast hb.symm b
    have DW u : dot (P.W0 u) (D b)=0 := geom.2.1 _ (B.dm d) _ _
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) u
    have ED u : dot (E u) (D b)=0 := Fin.cases (motive:=fun u=>dot (E u) (D b)=0) (qd d)
      (fun u=>Fin.addCases (motive:=fun u=>dot (E u.succ) (D b)=0)
        (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i u.succ d)
        (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j u.succ d) u) u
    exact against (D b) DW ED (fun u=>B.ed k u.succ d) a
  have off a b (ne : a≠b) : dot (D a) (D b)≤0 := B.doff _ _ (fun e=>ne (Fin.ext (congrArg (fun j : Fin B.b=>j.val) e)))
  exact ambient_full_polar_negative_cone (h:=n+4) (d:=2) G Gi D Di Dn off x
    (against x xw xe (fun u=>xt u.succ)) (fun a=>pol (Fin.cast hb.symm a))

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
