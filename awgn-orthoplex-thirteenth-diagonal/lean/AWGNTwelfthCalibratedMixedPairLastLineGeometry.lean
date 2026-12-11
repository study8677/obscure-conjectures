import AWGNTwelfthCalibratedMixedPairExteriorOrth

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)

set_option maxHeartbeats 12000000 in
theorem FirstMixedGuardFamilyPacket.calibrated_pair_last_line_geometry {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j₀ : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j₀ d P y} {I₀ : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I₀) (j k : Fin B.q) (ik : i≠k) (jk : j≠k)
    (rank : B.k i+1+B.k k=3) (e : Fin B.b) (ed : e≠d)
    (de : dot (v (B.D d)) (v (B.D e))=0)
    (dk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (wz : R0.Ω=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (op : ∀ a,R0.x a+r*(P.cov j).pk.val a=0)
    (sp : ∀ t,0<s t) (yl : ∀ a j,RealConverges (fun t=>Z t (B.F a) j) (y a j)) :
    let c1 := (⟨0,B.kpos j⟩ : Fin (B.k j)).succ
    let Head := joinVectors (B.activatesOneProbes i d)
      (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.A j c1)))
    let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
    CoordinateIndependent Head →
    (∀ a b,dot (P.W0 a) (Head b)=0) →
    let Q := joinVectors Head T
    ∃ sz : ((B.k i+1)+2)+B.k k=5,
      let E5 := fun a : Fin 5=>Q (Fin.cast sz.symm a)
      CoordinateIndependent E5 ∧ (∀ a b,dot (P.W0 a) (E5 b)=0) ∧
      (∀ a,dot (E5 a) (v (B.D e))=0) ∧ (∀ a,dot (E5 a) (P.cov k).pk.val=0) ∧
      (∀ a b,dot (E5 a) (y b)=0) ∧
      dot (v (B.D e)) (P.cov k).pk.val≤0 ∧ (∀ a,dot (v (B.D e)) (y a)≤0) := by
  intro c1 Head T HI HW Q
  obtain ⟨qe,qk,qy,ke,ye⟩ := R0.opposed_retained_pair_exterior_orthogonal j k (Ne.symm ik) jk e ed wz jz r rp op sp yl
  let p := fun i=>(P.cov i).pk
  let E := B.activatesOneProbes i d
  let G := v (B.D e)
  let good := fun D=>D∈base
  let gg := fun l=>simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k l)=>⟨l,a.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have ty l a (u : Fin (B.k l)) : dot (v (B.A l u.succ)) (y a)=0 := by
    simpa only [Fin.addCases_right] using (gg l).2.1 u (Fin.natAdd B.q a)
  have mk l a (u : Fin (B.k l)) : dot (v (B.A l u.succ)) (p a).val=0 := by
    simpa only [Fin.addCases_left] using (gg l).2.1 u (Fin.castAdd f a)
  let c₀ : Fin (B.k j) := ⟨0,B.kpos j⟩
  have E0 x (a : ∀ u : Fin (B.k i),dot (v (B.A i u.succ)) x=0) (b : dot (v (B.D d)) x=0) u :
      dot (E u) x=0 := Fin.addCases (motive:=fun u=>dot (E u) x=0)
      (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using a u)
      (fun _=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using b) u
  have probe x (ee : ∀ u,dot (E u) x=0) (q : dot (p j).val x=0) (t : dot (v (B.A j c1)) x=0) u : dot (Head u) x=0 :=
    Fin.addCases (motive:=fun u=>dot (Head u) x=0)
      (fun u=>by simpa only [Head,joinVectors,Fin.addCases_left] using ee u)
      (fun u=>by
        simp only [Head,joinVectors,Fin.addCases_right]
        exact Fin.cases (motive:=fun u=>dot (Fin.cases (motive:=fun _=>Fin (n+6)→R) (p j).val
          (fun _ : Fin 1=>v (B.A j c1)) u) x=0) q (fun _=>t) u) u
  have ht a b : dot (Head a) (T b)=0 := probe _
    (E0 _ (fun u=>B.ao i k ik u.succ b.succ) ((dot_comm _ _).trans (B.ed k b.succ d)))
    ((dot_comm _ _).trans (mk k j b)) (B.ao j k jk c1 b.succ) a
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ HI (B.tail_independent k) ht
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have wt a b : dot (P.W0 a) (T b)=0 := geo.2.1 _ (B.am k b.succ) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k b.succ)) a
  have qW a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simp only [Q,joinVectors,Fin.addCases_left];exact HW a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using wt a b) b
  have geom x (hh : ∀ u,dot (Head u) x=0) (tt : ∀ u,dot (T u) x=0) a :
      dot (Q a) x=0 := Fin.addCases (motive:=fun a=>dot (Q a) x=0)
        (fun a=>by simp only [Q,joinVectors,Fin.addCases_left];exact hh a)
        (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tt a) a
  have sz : ((B.k i+1)+2)+B.k k=5 := by omega
  refine ⟨sz,independent_rows_cast sz.symm _ qi,(fun a b=>qW a _),?_,?_,?_,ke,ye⟩
  · intro a
    exact geom G (probe _ (E0 _ (fun u=>B.ed i u.succ e) de) qe (B.ed j c1 e)) (fun u=>B.ed k u.succ e) _
  · intro a
    exact geom (p k).val (probe _ (E0 _ (mk i k) dk) qk (mk j k c₀)) (mk k k) _
  · intro a b
    exact geom _ (probe _ (fun u=>H.pY u b) (qy b) (ty j b c₀)) (ty k b) _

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
