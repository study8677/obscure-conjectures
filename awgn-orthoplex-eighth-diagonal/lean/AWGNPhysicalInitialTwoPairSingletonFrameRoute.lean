import AWGNPhysicalTwoPairSingletonRoute
import AWGNPhysicalPairSingletonReferenceGeometry
import AWGNActualMixedPairSingleton

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 5500000 in
theorem physical_initial_two_pair_singleton_frame_route {m n f : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (T : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (ba : ∀ i j,B i≠A j)
    (tg : good T) (ta : ∀ i,T≠A i) (tb : ∀ i,T≠B i)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (ft : ∀ i,F i≠T)
    (fi : ∀ i j,F i=F j→i=j)
    (X : Fin f→Fin (n+3)→R) (xl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (X i j))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (wL : ∀ D,good D→RealConverges (fun t=>rawCentroidInverse Z t D) (ω D))
    (vL : ∀ D,good D→∀ j,RealConverges (fun t=>rawCentroidInverse Z t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (fp : ∀ i,0<ω (F i)) (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (tz : ω T=0)
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (ra : ∀ j,v (A 1) j= -(cA*v (A 0) j)) (rb : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (ab : dot (v (A 0)) (v (B 0))=0)
    (ast : dot (v (A 0)) (v T)=0) (bst : dot (v (B 0)) (v T)=0) :
    ∃ τ : Nat→Nat, StrictSteps τ ∧
    ∃ a : PhysicalPairInitialPacket (fun t=>W (τ t)) W0 o A (fun t=>Z (τ t)) good (fun t=>s (τ t)) K S v,
    ∃ b : PhysicalPairInitialPacket (fun t=>W (τ t)) W0 o B (fun t=>Z (τ t)) good (fun t=>s (τ t)) K S v,
    let U : Nat→Option (Option (Fin f))→Fin (n+3)→R := fun t=>fun
      | none=>a.rawMean t
      | some none=>b.rawMean t
      | some (some i)=>Z (τ t) (F i)
    (∀ i j,i≠j→∃ h,0≤h ∧ RealConverges (fun t=>dot (U t i) (U t j)) h) ∨
    ((∀ i,X i=(fun _=>0)) ∧
      ((a.L=0 ∧ ∃ c:R,c<0 ∧ (∀ j,a.q j=c*v T j) ∧
         ∀ j,RealConverges (fun t=>b.projected t j) 0) ∨
       (b.L=0 ∧ ∃ c:R,c<0 ∧ (∀ j,b.q j=c*v T j) ∧
         ∀ j,RealConverges (fun t=>a.projected t j) 0))) := by
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hW,_,_,_,gc,xc,sm,gs,xs,cap⟩ := frame
  have Pos D (gd : good D) (z : ω D=0) : 0<dot (v D) (v D) := by
    have M := mass D gd
    rw [z,AwgnFieldToolkit.zero_add] at M
    exact centroid_heavy_self_positive _ M
  have ap := Pos _ (ag 0) (az 0)
  have bp := Pos _ (bg 0) (bz 0)
  have tp := Pos _ tg tz
  have E := three_orthogonal_reference_independent (v T) (v (A 0)) (v (B 0)) tp ap bp
    (by rw [dot_comm];exact ast) (by rw [dot_comm];exact bst) ab
  obtain ⟨Wo,Woo⟩ := physical_owner_orthonormal_limit W W0 WL
    (fun t i=>centroidRawProfile (Z t (o i))) s H (fun i=>shr _ (og i))
    (fun t i j=>by have P:=gc t i j;grind only)
  have norm D (gd : good D) := physical_raw_inverse_limit_normal W W0 WL o Z s Q
    (fun i=>shr _ (og i)) D (v D) (vL D gd) (fun t i=>xc t D gd i)
  have Fident i := physical_finite_inverse_limit_identification Z (F i) (ω (F i)) (v (F i)) (X i)
    (wL _ (fg i)) (vL _ (fg i)) (xl i)
  have Fnorm i : ∀ j,dot (W0 j) (X i)=0 := by
    apply physical_finite_limit_normal_of_scaled _ _ (fp i)
    rw [←Fident i]
    exact norm _ (fg i)
  have Az i : RealConverges (fun t=>rawCentroidInverse Z t (A i)) 0 := by simpa only [az] using wL _ (ag i)
  have Bz i : RealConverges (fun t=>rawCentroidInverse Z t (B i)) 0 := by simpa only [bz] using wL _ (bg i)
  have Tz : RealConverges (fun t=>rawCentroidInverse Z t T) 0 := by simpa only [tz] using wL _ tg
  have FA i := physical_finite_limit_opposite_pair_orthogonal Z A (F i) (fun j=>v (A j)) (X i) cA ca K ra
    Az (fun j=>vL _ (ag j)) (xl i) (fun t j=>cap t _ _ (ag j) (fg i) (Ne.symm (fa i j)))
  have FB i := physical_finite_limit_opposite_pair_orthogonal Z B (F i) (fun j=>v (B j)) (X i) cB cb K rb
    Bz (fun j=>vL _ (bg j)) (xl i) (fun t j=>cap t _ _ (bg j) (fg i) (Ne.symm (fb i j)))
  obtain ⟨τ,ts,⟨a,b⟩⟩ := physical_two_opposite_pairs_initial_packets W W0 hW WL o A Z good og ag s
    K H Q S G s0 H0 Q0 S0 G0 ω v B bg cA cB ca cb ap bp ra rb az bz wL vL shr gc xc sm gs xs cap
  have J (X : Nat→R) (x : R) (h : RealConverges X x) := limit_along_strict_steps X x h τ ts
  have aq := a.external_opposite_orth bg ba (fun i=>J _ _ (Bz i)) (fun i j=>J _ _ (vL _ (bg i) j)) cB cb rb
  have bq := b.external_opposite_orth ag (fun i j=>Ne.symm (ba j i))
    (fun i=>J _ _ (Az i)) (fun i j=>J _ _ (vL _ (ag i) j)) cA ca ra
  have En D (h : D=T ∨ D=A 0 ∨ D=B 0) : ∀ j,dot (W0 j) (v D)=0 := by
    rcases h with h|h|h <;> subst D
    · exact norm _ tg
    · exact norm _ (ag 0)
    · exact norm _ (bg 0)
  exact ⟨τ,ts,a,b,physical_two_pair_singleton_route (fun t=>W (τ t)) W0 o A B
    (fun t=>Z (τ t)) good (fun t=>s (τ t)) K S v a b bg ba (fun t=>s0 (τ t))
    T tg ta tb F fg fa fb ft fi X (fun i j=>J _ _ (xl i j)) (fun t=>cap (τ t)) Wo Woo bq aq Fnorm FA FB
    E En ast bst tp ω fp (fun i=>J _ _ (wL _ (fg i))) (fun i=>by rw [←Fident i];exact mass _ (fg i))
    (J _ _ Tz) (fun j=>J _ _ (vL _ tg j))⟩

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
