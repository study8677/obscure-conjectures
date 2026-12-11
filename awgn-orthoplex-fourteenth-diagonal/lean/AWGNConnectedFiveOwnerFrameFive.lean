import AWGNGenericHeadRotation
import AWGNSimplexProperTailReferenceTest
import AWGNTriangleOwnerFrame
import AWGNAugmentedHeadRotationFive
import AWGNPartialSpanMovingBalance
import AWGNAugmentedHeadRotation
import AWGNOwnedMacroScoreEnvelope
import AWGNGeneralHeadSpanMacroEnergy
import AWGNFullSpanOwnedFrameClosure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum coordinates CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)

def pentaAnchor {k : Nat} (i : Fin 5) : Fin (5+k) := Fin.castAdd k i
def pentaResidual {k : Nat} (i : Fin k) : Fin (5+k) := Fin.natAdd 5 i

set_option maxHeartbeats 1800000 in
theorem weighted_connected_five_with_owner_frame_five {m n k : Nat}
    {V : Fin m→Fin (n+5)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+5)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (W : Nat→Fin n→Fin (n+5)→R) (hW : ∀ t,CoordinateIndependent (W t))
    (owner : Fin n→CentroidBlock m)
    (A : Fin 5→CentroidBlock m) (F : Fin k→CentroidBlock m) (disj : ∀ i j,A i≠F j)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (W0 : Fin n→Fin (n+5)→R) (hWl : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (s : Nat→R) (K S G H Q M : R)
    (s0 : ∀ t,0≤s t) (sl : RealConverges s 0)
    (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q) (M0 : 0≤M)
    (w : Nat→Fin 5→R) (w0 : ∀ t i,0<w t i) (wl : ∀ i,RealConverges (fun t=>w t i) 0)
    (va : Fin 5→Fin (n+5)→R) (vf : Fin k→Fin (n+5)→R) (ma : ∀ i,0<coordSize (va i))
    (lam : Fin 5→R) (lp : ∀ i,0<lam i) (lm : finSum lam=1)
    (dep : coordinates va lam=(fun _=>0))
    (aff : ∀ c : Fin 5→R,finSum c=0→coordinates va c=(fun _=>0)→∀ i,c i=0)
    (tind : CoordinateIndependent (fun i : Fin 4=>va i.succ))
    (perpF : ∀ i j,dot (va j) (vf i)=0)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let prof := fun t B=>centroidRawProfile (Z t B)
    (∀ i j,RealConverges (fun t=>w t i*Z t (A i) j) (va i j)) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) (vf i j)) →
    (∀ i,RealConverges (fun t=>s t*prof t (A i)) 0) →
    (∀ i,RealConverges (fun t=>s t*prof t (F i)) 0) →
    (∀ i,RealConverges (fun t=>s t*prof t (owner i)) 0) →
    (∀ t j,prof t (F j)≤M) →
    (∀ t j,(∀ i,owner j≠A i)→prof t (owner j)≤M) →
    (∀ t i j,dot (Z t (A i)) (Z t (F j))≤K) →
    (∀ t i j,owner i≠owner j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (owner i)) (Z t (owner j)))) →
    (∀ t i j,owner j≠A i→realAbs (dot (W t j) (Z t (A i)))≤(S*s t)*(K-dot (Z t (owner j)) (Z t (A i)))) →
    (∀ t i j,owner i≠F j→realAbs (dot (W t i) (Z t (F j)))≤(S*s t)*(K-dot (Z t (owner i)) (Z t (F j)))) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*prof t (owner i)*prof t (owner j)) →
    (∀ t i j,realAbs (dot (Z t (A i)) (W t j))≤(Q*s t)*prof t (A i)*prof t (owner j)) →
    (∀ t i j,realAbs (dot (Z t (F i)) (W t j))≤(Q*s t)*prof t (F i)*prof t (owner j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>prof t (owner i)*prof t (owner i))≤1/2) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z prof hvA hvF shrA shrF shrW bnd free upper gsharp xsharp ysharp gcoarse xcoarse ycoarse small
  let zs : Nat→Fin (5+k)→Fin (n+5)→R := fun t=>Fin.addCases (fun i=>Z t (A i)) (fun i=>Z t (F i))
  let v : Fin (5+k)→Fin (n+5)→R := Fin.addCases va vf
  let ws : Nat→Fin (5+k)→R := fun t=>Fin.addCases (w t) (fun _ : Fin k=>(1:R))
  let ps : Nat→Fin (5+k)→R := fun t=>Fin.addCases (fun i=>prof t (A i)) (fun i=>prof t (F i))
  have al t i : zs t (pentaAnchor i)=Z t (A i) := by simp [zs,pentaAnchor]
  have fl t i : zs t (pentaResidual i)=Z t (F i) := by simp [zs,pentaResidual]
  have av i : v (pentaAnchor i)=va i := by simp [v,pentaAnchor]
  have fv i : v (pentaResidual i)=vf i := by simp [v,pentaResidual]
  have wa t i : ws t (pentaAnchor i)=w t i := by simp [ws,pentaAnchor]
  have pa t i : ps t (pentaAnchor i)=prof t (A i) := by simp [ps,pentaAnchor]
  have zshr i : RealConverges (fun t=>s t*ps t i) 0 := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [ps,Fin.addCases_left] using shrA i
    · simpa only [ps,Fin.addCases_right] using shrF i
  have zhw t i : 0≤ws t i := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [ws,Fin.addCases_left] using le_of_lt (w0 t i)
    · simp only [ws,Fin.addCases_right]; grind
  have zh i j : RealConverges (fun t=>ws t i*zs t i j) (v i j) := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [ws,zs,v,Fin.addCases_left] using hvA i j
    · simpa only [ws,zs,v,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using hvF i j
  have wnA i : RealConverges (fun t=>w t i*prof t (A i)) (coordSize (va i)) := by
    have Q := weighted_site_profile_limit zs (fun t=>w t i) 0 (va i) (pentaAnchor i)
      (fun t=>le_of_lt (w0 t i)) (wl i) (by simpa only [al] using hvA i)
    simpa only [siteProfile,al,prof,centroidRawProfile,AwgnFieldToolkit.zero_add] using Q
  have wn i : ∃ b,RealConverges (fun t=>ws t i*ps t i) b := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · exact ⟨_,by simpa only [ws,ps,Fin.addCases_left] using wnA i⟩
    · refine ⟨1+coordSize (vf i),?_⟩
      simpa only [ws,ps,prof,Fin.addCases_right,centroidRawProfile,Lean.Grind.Semiring.one_mul] using
        limit_add _ _ _ _ (limit_const (1:R)) (coord_size_general_limit _ _ (hvF i))
  have CG t i j : realAbs (axisDefect (W t) i j)≤H*(s t*prof t (owner i))*(s t*prof t (owner j)) := by
    have E := gcoarse t i j
    grind only
  have CM t l j : realAbs (dot (zs t l) (W t j))≤Q*(s t*prof t (owner j))*ps t l := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) l
    · have E := xcoarse t i j
      simp only [zs,ps,Fin.addCases_left]
      grind only
    · have E := ycoarse t i j
      simp only [zs,ps,Fin.addCases_right]
      grind only
  obtain ⟨J,cJ,no,proj⟩ := canonical_normal_projection_inputs W W0 hW hWl s
    (fun t i=>prof t (owner i)) H Q shrW zs ws v zhw zh ps wn CG CM
  let E := fun t i=>J.run (W t i)
  let hE := fun t=>fixed_map_preserves_frame_independence J (W t) (hW t)
  let Y := fun t i=>orthogonalResidual (E t) (hE t) (J.run (zs t i))
  have yl i j : RealConverges (fun t=>w t i*Y t (pentaAnchor i) j) (J.run (va i) j) := by
    simpa only [Y,E,hE,wa,av] using proj (pentaAnchor i) j
  have yF i j : RealConverges (fun t=>Y t (pentaResidual i) j) (J.run (vf i) j) := by
    have q := proj (pentaResidual i) j
    rw [fv] at q
    simpa only [Y,E,hE,ws,pentaResidual,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using q
  let u := fun i=>J.run (va i)
  let z := fun i=>J.run (vf i)
  let r0 : Fin 4→Fin (n+5)→R := fun i=>u i.succ
  let Rm : Nat→Fin 4→Fin (n+5)→R := fun t i j=>w t i.succ*Y t (pentaAnchor i.succ) j
  have Rl i j : RealConverges (fun t=>Rm t i j) (r0 i j) := yl i.succ j
  have ui : CoordinateIndependent r0 := fixed_map_preserves_frame_independence J _ tind
  have ud : coordinates u lam=(fun _=>0) := by
    change coordinates (fun i=>J.run (va i)) lam=_
    rw [←fixed_orthogonal_map_coordinates,dep,fixed_orthogonal_map_zero]
  have ua (b : Fin 5→R) (b0 : finSum b=0) (bz : coordinates u b=(fun _=>0)) : ∀ i,b i=0 := by
    apply aff b b0
    apply orthogonal_map_injective J
    rw [fixed_orthogonal_map_coordinates,fixed_orthogonal_map_zero]
    exact bz
  obtain ⟨N,V,α,LA,α0,α1,la0,bal,cancel,lb⟩ := partial_span_moving_balance
    (fun t i=>Y t (pentaAnchor i)) Rm w (fun t i=>prof t (A i)) s Q
    w0 (fun _ _=>centroid_raw_profile_nonneg _) s0 Q0 u r0 yl Rl lam lp lm ud
    (simplex_proper_tail_reference_test u lam (lp 0) ud ua)
    (fun i=>coordSize (va i)) ma wnA shrA
  let τ := fun t=> (t+N)+V
  have sh (g : Nat→R) (a : R) (h : RealConverges g a) :=
    convergence_after_common_tail _ _ (convergence_after_common_tail _ _ h V) N
  let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
  let P := fun t=>orthogonalResidual (E (τ t)) (hE (τ t)) (J.run (U t))
  have Pbal t : P t=coordinates (fun i=>Y (τ t) (pentaAnchor i)) (α t) := by
    unfold P U
    rw [fixed_orthogonal_map_coordinates,weighted_projection_residual_commute]
    simp only [Y,al]
  have PA t i : dot (E (τ t) i) (P t)=0 := orthogonal_residual_spec _ _ _ _
  have PB t j : dot (Rm (τ t) j) (P t)=0 := by rw [Pbal];exact cancel t j
  obtain ⟨c,eo,ep⟩ := last_independent_reference_residual r0 ui
  let rH := fun i : Fin 3=>r0 (Fin.castAdd 1 i)
  let rM := fun t (i : Fin 3)=>Rm (τ t) (Fin.castAdd 1 i)
  let e := fun j=>r0 3 j-coordinates rH c j
  let p := fun t j=>Rm (τ t) 3 j-coordinates (rM t) c j
  have eorth i : dot (rH i) e=0 := eo i
  have epos : 0<dot e e := ep
  have pl j : RealConverges (fun t=>p t j) (e j) := by
    have L := limit_finSum (fun t i=>c i*rM t i j) (fun i=>c i*rH i j)
      (fun i=>limit_mul _ _ _ _ (limit_const (c i)) (sh _ _ (Rl (Fin.castAdd 1 i) j)))
    exact limit_sub _ _ _ _ (sh _ _ (Rl 3 j)) L
  have po t : dot (p t) (P t)=0 := by
    rw [dot_comm]
    unfold p
    rw [AwgnFieldProjection.dot_sub,dot_comm (P t) (Rm (τ t) 3),PB t 3,dot_coordinates]
    have Q (i : Fin 3) : dot (P t) (rM t i)=0 := by rw [dot_comm];exact PB t (Fin.castAdd 1 i)
    simp only [Q,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero,show (0:R)-0=0 by grind only]
  have uh i j : u i (Fin.castAdd 5 j)=0 := by
    simpa only [av] using no (pentaAnchor i) j
  have zh' i j : z i (Fin.castAdd 5 j)=0 := by
    simpa only [fv] using no (pentaResidual i) j
  let B0 : Fin n→Fin (n+5)→R := fun i=>AwgnFieldProjection.basisVec (Fin.castAdd 5 i)
  let AE : Nat→Fin (n+3)→Fin (n+5)→R := fun t=>AwgnFieldProjection.joinVectors (E (τ t)) (rM t)
  let AE0 : Fin (n+3)→Fin (n+5)→R := AwgnFieldProjection.joinVectors B0 rH
  have AEl i j : RealConverges (fun t=>AE t i j) (AE0 i j) := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [AE,AE0,AwgnFieldProjection.joinVectors,Fin.addCases_left] using sh _ _ (cJ i j)
    · simpa only [AE,AE0,AwgnFieldProjection.joinVectors,Fin.addCases_right] using sh _ _ (Rl (Fin.castAdd 1 i) j)
  have AEP (t : Nat) (i : Fin (n+3)) : dot (AE t i) (P t)=0 := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [AE,AwgnFieldProjection.joinVectors,Fin.addCases_left] using PA t i
    · simpa only [AE,AwgnFieldProjection.joinVectors,Fin.addCases_right] using PB t (Fin.castAdd 1 i)
  have rHi : CoordinateIndependent rH := independent_prefix_rows r0 ui
  have AEi : CoordinateIndependent AE0 :=
    AwgnFieldProjection.independent_orthogonal_join B0 rH indexed_basis_head_independent rHi
      (fun i j=>by unfold B0;rw [dot_comm,basis_dot];exact uh (Fin.castAdd 1 j).succ i)
  obtain ⟨D,Dh,Dz⟩ := canonical_head_polar_transport (p:=n+3) (d:=2) AE0 AEi
  let DJ := FixedOrthogonalMap.compose D J
  have rz i j : dot (r0 j) (z i)=0 := by
    change dot (J.run (va j.succ)) (J.run (vf i))=0
    rw [J.dot_preserve]
    exact perpF i j.succ
  have dez i : dot e (z i)=0 := by
    rw [dot_comm]
    unfold e
    rw [AwgnFieldProjection.dot_sub,dot_comm (z i) (r0 3),rz,dot_coordinates]
    have Q (j : Fin 3) : dot (z i) (rH j)=0 := by rw [dot_comm];exact rz i _
    simp only [Q,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero,show (0:R)-0=0 by grind only]
  have eh : ∀ i : Fin (n+3),D.run e (Fin.castAdd 2 i)=0 := by
    apply Dh e
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simp only [AE0,AwgnFieldProjection.joinVectors,Fin.addCases_left]
      unfold B0 e coordinates
      rw [dot_comm,basis_dot]
      have z0 : r0 3 (Fin.castAdd 5 j)=0 := uh 4 j
      have z1 (i : Fin 3) : rH i (Fin.castAdd 5 j)=0 := uh (Fin.castAdd 1 i).succ j
      simp only [z0,z1,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero,show (0:R)-0=0 by grind only]
    · simpa only [AE0,AwgnFieldProjection.joinVectors,Fin.addCases_right] using eorth j
  have Dzh i : ∀ j : Fin (n+3),D.run (z i) (Fin.castAdd 2 j)=0 := by
    apply Dh (z i)
    intro j
    refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · simp only [AE0,AwgnFieldProjection.joinVectors,Fin.addCases_left]
      unfold B0
      rw [dot_comm,basis_dot,zh']
    · simpa only [AE0,AwgnFieldProjection.joinVectors,Fin.addCases_right] using rz i (Fin.castAdd 1 j)
  have epshift : RealConverges (fun t=>s (τ t)*s (τ t)*(2*(Q*finSum (fun i=>α t i*prof (τ t) (A i))))*LA t) 0 := by
    have ee : (fun t=>2*Q*finSum (fun i=>α t i*prof (τ t) (A i))*s (τ t)*s (τ t)*LA t)=
        (fun t=>s (τ t)*s (τ t)*(2*(Q*finSum (fun i=>α t i*prof (τ t) (A i))))*LA t) := by
      funext t;grind only
    rwa [←ee]
  obtain ⟨a,b,al',bl',a0,b0,uc,err⟩ :=
    owned_macro_score_envelope (fun t=>Z (τ t)) (fun t=>W (τ t)) (fun t=>hW (τ t)) owner A F disj
      α LA (fun t=>s (τ t)) M K S G H Q (fun t=>s0 (τ t)) (sh _ _ sl)
      S0 G0 H0 Q0 la0 M0 α0 α1 (fun i=>sh _ _ (shrA i)) epshift bal
      (fun t=>bnd (τ t)) (fun t=>free (τ t)) (fun t=>upper (τ t))
      (fun t=>gsharp (τ t)) (fun t=>xsharp (τ t)) (fun t=>ysharp (τ t))
      (fun t=>gcoarse (τ t)) (fun t=>xcoarse (τ t)) (fun t=>ycoarse (τ t)) (fun t=>small (τ t))
  have eqErr t i :
      dot (orthogonalResidual (W (τ t)) (hW (τ t)) (U t))
        (orthogonalResidual (W (τ t)) (hW (τ t)) (Z (τ t) (F i))) =
      dot (P t) (Y (τ t) (pentaResidual i)) := by
    rw [←J.dot_preserve]
    unfold P Y
    rw [fixed_map_preserves_residual,fixed_map_preserves_residual,fl]
  have low := balanced_macro_energy_general_head_span (f:=n+3) (d:=0) (h:=4) C hfull reg ho
    (fun t=>X (τ t)) (fun i j=>sh _ _ (hX i j)) (fun t=>T (τ t))
    A F am fm r ra rf α α0 α1 DJ (fun t i=>D.run (AE t i)) (fun i=>D.run (AE0 i))
    (fun i j=>D.preserves_limits _ _ (AEl i) j) Dz
    (fun t=>D.run (P t)) (fun t=>D.run (p t)) (fun t i=>D.run (Y (τ t) (pentaResidual i)))
    (D.run e) (fun i=>D.run (z i)) (fun j=>D.preserves_limits _ _ pl j)
    (by rw [D.dot_preserve];exact epos) (fun t=>by rw [D.dot_preserve];exact po t)
    (fun i=>by rw [D.dot_preserve];exact dez i)
    (fun t i=>by rw [D.dot_preserve];exact AEP t i) eh Dzh
    (fun i j=>D.preserves_limits _ _ (fun l=>sh _ _ (yF i l)) j)
    (fun i j=>DJ.preserves_limits _ _ (fun l=>sh _ _ (hvF i l)) j)
    a b K al' bl' a0 b0 φ φ0 φ1 uc (fun t i=>by rw [D.dot_preserve,←eqErr];exact err t i)
  intro ε he
  obtain ⟨B,HB⟩ := low ε he
  refine ⟨B+N+V,fun t ht=>?_⟩
  have h := HB (t-(N+V)) (by omega)
  have E' : τ (t-(N+V))=t := by dsimp [τ];omega
  rw [Nat.sub_zero] at h
  rwa [E'] at h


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
