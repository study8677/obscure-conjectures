import AWGNOwnedFourRayBothSides
import AWGNOwnedFourRayFrameGeometry
import AWGNOwnedFourRaySideAssemble
import AWGNWeightedFourMacroEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent dot_comm dot_coordinates IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 1800000 in
theorem weighted_four_rays_with_owner_frame {m n f : Nat}
    {V0 : Fin m→Fin (n+2)→R} {L} {O : OriginData V0 L} (C : IndexedRank V0 O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X0 : Nat→Fin m→Fin (n+2)→R)
    (hX : ∀ i j,RealConverges (fun t=>X0 t i j) (V0 i j)) (T : Nat→R)
    (W : Nat→Fin n→Fin (n+2)→R) (hW : ∀ t,CoordinateIndependent (W t))
    (o : Fin n→CentroidBlock m)
    (A B : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ab : ∀ i j,A i≠B j) (af : ∀ i j,A i≠F j)
    (bf : ∀ i j,B i≠F j)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (ret : CentroidBlock m→Fin (f+2))
    (ra : ∀ i,ret (A i)=0) (rb : ∀ i,ret (B i)=(0:Fin (f+1)).succ)
    (rf : ∀ i,ret (F i)=i.succ.succ)
    (W0 : Fin n→Fin (n+2)→R) (wL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (s : Nat→R) (M K S G H Q : R)
    (s0 : ∀ t,0≤s t) (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q) (M0 : 0≤M)
    (wA wB : Nat→Fin 2→R) (wAp : ∀ t i,0<wA t i) (wBp : ∀ t i,0<wB t i)
    (wAl : ∀ i,RealConverges (fun t=>wA t i) 0)
    (wBl : ∀ i,RealConverges (fun t=>wB t i) 0)
    (va vb : Fin 2→Fin (n+2)→R) (vf : Fin f→Fin (n+2)→R)
    (ma : ∀ i,coordSize (va i)=1) (mb : ∀ i,coordSize (vb i)=1)
    (oppA : ∃ p q:R,0<p ∧ 0<q ∧ ∀ j,p*va 0 j+q*va 1 j=0)
    (oppB : ∃ p q:R,0<p ∧ 0<q ∧ ∀ j,p*vb 0 j+q*vb 1 j=0)
    (ort : dot (va 0) (vb 0)=0)
    (polA : ∀ i j,dot (va i) (vf j)≤0) (polB : ∀ i j,dot (vb i) (vf j)≤0)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    let X := centroidCodeScaled X0 T
    let N := fun t B=>centroidRawProfile (X t B)
    (∀ i j,RealConverges (fun t=>wA t i*X t (A i) j) (va i j)) →
    (∀ i j,RealConverges (fun t=>wB t i*X t (B i) j) (vb i j)) →
    (∀ i j,RealConverges (fun t=>X t (F i) j) (vf i j)) →
    (∀ i,RealConverges (fun t=>s t*N t (F i)) 0) →
    (∀ i,RealConverges (fun t=>s t*N t (A i)) 0) →
    (∀ i,RealConverges (fun t=>s t*N t (B i)) 0) →
    (∀ i,RealConverges (fun t=>s t*N t (o i)) 0) →
    (∀ t j,(∀ i,o j≠A i)→(∀ i,o j≠B i)→N t (o j)≤M) →
    (∀ t i j,dot (X t (A i)) (X t (B j))≤K) →
    (∀ t i j,dot (X t (A i)) (X t (F j))≤K) →
    (∀ t i j,dot (X t (B i)) (X t (F j))≤K) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (X t (o i)) (X t (o j)))) →
    (∀ t i Z,Z∈centroidBlocks C→o i≠Z→realAbs (dot (W t i) (X t Z))≤(S*s t)*(K-dot (X t (o i)) (X t Z))) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t i Z,Z∈centroidBlocks C→realAbs (dot (X t Z) (W t i))≤(Q*s t)*N t Z*N t (o i)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+2:Nat):R)*((f+2:Nat):R)-((f+2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X0 t) := by
  intro X N hvA hvB hvF shrF shrA shrB shrO free upper finiteA finiteB sg sm cg cm small
  let pack {P : Type} (a b : Fin 2→P) (z : Fin f→P) : Fin (4+f)→P := fun q=>Fin.addCases (motive:=fun _=>P) (fun r=>Fin.addCases (motive:=fun _=>P) a b r) z q
  have ea {P : Type} (a b : Fin 2→P) (z : Fin f→P) i : pack a b z (triA (a:=2) (b:=2) (f:=f) i)=a i := by
    simp only [pack,triA,Fin.addCases_left]
  have eb {P : Type} (a b : Fin 2→P) (z : Fin f→P) i : pack a b z (triB (a:=2) (b:=2) (f:=f) i)=b i := by
    simp only [pack,triB,Fin.addCases_left,Fin.addCases_right]
  have ef {P : Type} (a b : Fin 2→P) (z : Fin f→P) i : pack a b z (triF (a:=2) (b:=2) (f:=f) i)=z i := by
    simp only [pack,triF,Fin.addCases_right]
  have cases {p : Fin (4+f)→Prop} (a : ∀ i,p (triA (a:=2) (b:=2) (f:=f) i)) (b : ∀ i,p (triB (a:=2) (b:=2) (f:=f) i)) (c : ∀ i,p (triF (a:=2) (b:=2) (f:=f) i)) (i : Fin (4+f)) : p i :=
    Fin.addCases (m:=4) (n:=f) (motive:=p) (fun q=>Fin.addCases (m:=2) (n:=2) (motive:=fun r=>p (Fin.castAdd f r)) a b q) c i
  let Lc := pack A B F
  let z := fun t i=>X t (Lc i)
  let ps := fun t i=>N t (Lc i)
  let w := fun t=>pack (wA t) (wB t) (fun _=>(1:R))
  let ω := pack (fun _=>(0:R)) (fun _=>0) (fun _=>1)
  let v := pack va vb vf
  let mass := pack (fun _=>(1:R)) (fun _=>1) (fun i=>1+coordSize (vf i))
  have mem : ∀ i,Lc i∈centroidBlocks C :=
    cases (fun i=>by simpa only [Lc,ea] using am i) (fun i=>by simpa only [Lc,eb] using bm i) (fun i=>by simpa only [Lc,ef] using fm i)
  have wp t : ∀ i,0<w t i :=
    cases (fun i=>by simpa only [w,ea] using wAp t i) (fun i=>by simpa only [w,eb] using wBp t i)
      (fun i=>by simp only [w,ef];grind)
  have wl : ∀ i,RealConverges (fun t=>w t i) (ω i) :=
    cases (fun i=>by simpa only [w,ω,ea] using wAl i) (fun i=>by simpa only [w,ω,eb] using wBl i)
      (fun i=>by simp only [w,ω,ef]; exact limit_const 1)
  have zv : ∀ i j,RealConverges (fun t=>w t i*z t i j) (v i j) :=
    cases (fun i j=>by simpa only [w,z,Lc,v,ea] using hvA i j)
      (fun i j=>by simpa only [w,z,Lc,v,eb] using hvB i j)
      (fun i j=>by simpa only [w,z,Lc,v,ef,Lean.Grind.Semiring.one_mul] using hvF i j)
  have zm : ∀ i,RealConverges (fun t=>w t i*ps t i) (mass i) := by
    apply cases
    · intro i
      have P := weighted_site_profile_limit (fun t j=>X t (A j)) (fun t=>wA t i) 0 (va i) i
        (fun t=>AwgnFieldToolkit.le_of_lt (wAp t i)) (wAl i) (hvA i)
      simpa only [w,ps,Lc,mass,ea,N,siteProfile,centroidRawProfile,AwgnFieldToolkit.zero_add,ma] using P
    · intro i
      have P := weighted_site_profile_limit (fun t j=>X t (B j)) (fun t=>wB t i) 0 (vb i) i
        (fun t=>AwgnFieldToolkit.le_of_lt (wBp t i)) (wBl i) (hvB i)
      simpa only [w,ps,Lc,mass,eb,N,siteProfile,centroidRawProfile,AwgnFieldToolkit.zero_add,mb] using P
    · intro i
      simpa only [w,ps,Lc,mass,ef,N,centroidRawProfile,Lean.Grind.Semiring.one_mul] using
        limit_add _ _ _ _ (limit_const (1:R)) (coord_size_general_limit _ _ (hvF i))
  have zs : ∀ i,RealConverges (fun t=>s t*ps t i) 0 :=
    cases (fun i=>by simpa only [ps,Lc,ea] using shrA i) (fun i=>by simpa only [ps,Lc,eb] using shrB i)
      (fun i=>by simpa only [ps,Lc,ef] using shrF i)
  have cG t i j : realAbs (axisDefect (W t) i j)≤H*(s t*N t (o i))*(s t*N t (o j)) := by
    have P := cg t i j
    grind only
  have cM t l i : realAbs (dot (z t l) (W t i))≤Q*(s t*N t (o i))*ps t l := by
    have P := cm t i (Lc l) (mem l)
    dsimp [z,ps]
    grind only
  obtain ⟨J,U,α,β,LA,LB,EA,EB,ea0,eb0,a0,a1,la0,b0,b1,lb0,balA,balB,lA,lB,orth,lineA,lineB,eL,bL,
    ampA,ampB,pZ,xZ⟩ :=
    owned_four_ray_geometry_original_frame W hW W0 wL (fun t i=>N t (o i)) H z w ps ω mass s Q
      (fun t i=>centroid_raw_profile_nonneg (X t (Lc i))) s0 Q0 wp wl zs
      (fun i=>by simp only [ω,ea]) (fun i=>by simp only [ω,eb])
      (fun i=>by simp only [mass,ea];grind) (fun i=>by simp only [mass,eb];grind) zm
      (fun t r=>by simp only [w,ef]) v zv cG cM shrO
      (fun i=>by simpa only [v,ea] using centroid_heavy_self_positive _ (ma i))
      (by simpa only [v,eb] using centroid_heavy_self_positive _ (mb 0))
      (by simpa only [v,ea] using oppA) (by simpa only [v,eb] using oppB)
      (by simpa only [v,ea,eb] using ort)
      (fun i j=>by simpa only [v,ea,ef] using polA i j) (fun i j=>by simpa only [v,eb,ef] using polB i j)
  let τ := fun t=>(t+J)+U
  have tail (g : Nat→R) (a : R) (l : RealConverges g a) : RealConverges (fun t=>g (τ t)) a :=
    convergence_after_common_tail _ _ (convergence_after_common_tail _ _ l U) J
  have ca : RealConverges (fun t=>s (τ t)*s (τ t)*(2*(Q*finSum (fun i=>α t i*N (τ t) (A i))))*LA t) 0 := by
    have L := lA
    simp only [ps,Lc,ea] at L
    have eq : (fun t=>(2*Q*finSum (fun i=>α t i*N (τ t) (A i)))*s (τ t)*s (τ t)*LA t)=
        (fun t=>s (τ t)*s (τ t)*(2*(Q*finSum (fun i=>α t i*N (τ t) (A i))))*LA t) := by funext t;grind only
    rwa [eq] at L
  have cb : RealConverges (fun t=>s (τ t)*s (τ t)*(Q*finSum (fun i=>β t i*N (τ t) (B i)))*LB t) 0 := by
    apply half_converging_balanced_coefficient
    have L := lB
    simp only [ps,Lc,eb] at L
    have eq : (fun t=>(2*Q*finSum (fun i=>β t i*N (τ t) (B i)))*s (τ t)*s (τ t)*LB t)=
        (fun t=>2*(s (τ t)*s (τ t)*(Q*finSum (fun i=>β t i*N (τ t) (B i)))*LB t)) := by funext t;grind only
    rwa [eq] at L
  have ff i j : RealConverges (fun t=>X (τ t) (F i) j) 0 := by
    simpa only [z,Lc,ef] using xZ i j
  have fprof i : RealConverges (fun t=>N (τ t) (F i)) 1 := by
    have L := limit_add _ _ _ _ (limit_const (1:R)) (coord_size_general_limit _ _ (ff i))
    simpa only [N,centroidRawProfile,coordSize,realAbs,ite_eq_left (show (0:R)≤0 from AwgnFieldToolkit.le_refl),
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] using L
  have fdot i j : RealConverges (fun t=>dot (X (τ t) (F i)) (X (τ t) (F j))) 0 := by
    simpa only [AwgnFieldProjection.dot_zero_right] using limit_dot _ _ _ _ (ff i) (ff j)
  have shiftX t D : centroidCodeScaled (fun t=>X0 (τ t)) (fun t=>T (τ t)) t D=X (τ t) D := rfl
  have low := owned_four_both_sides_from_balance C hfull reg ho (fun t=>X0 (τ t)) (fun i j=>tail _ _ (hX i j))
    (fun t=>T (τ t)) (fun t=>W (τ t)) (fun t=>hW (τ t)) o A B F ab af bf am bm fm ret ra rb rf
    α β a0 b0 a1 b1 LA LB (fun t=>s (τ t)) M K S G H Q (fun t=>s0 (τ t)) S0 G0 H0 Q0 la0 lb0 M0
    EA EB ea0 eb0 (fun _ _=>0) (fun _=>1) eL bL φ φ0 φ1
    (fun i=>tail _ _ (shrA i)) (fun i=>tail _ _ (shrB i)) (fun i=>tail _ _ (shrO i)) ca cb
    (fun t i=>by simpa only [shiftX,τ,N,ps,Lc,ea] using balA t i) (fun t i=>by simpa only [shiftX,τ,N,ps,Lc,eb] using balB t i)
    (fun t=>free (τ t)) (fun t=>upper (τ t)) (fun t=>finiteA (τ t)) (fun t=>finiteB (τ t))
    (fun t=>sg (τ t)) (fun t=>sm (τ t)) (fun t=>cg (τ t)) (fun t=>cm (τ t)) (fun t=>small (τ t))
    (fun t=>by simpa only [shiftX,τ,z,Lc,ea,eb] using orth t)
    (fun t=>by simpa only [shiftX,τ,z,Lc,ea] using lineA t)
    (by simpa only [shiftX,τ,z,Lc,eb] using ampB)
    (fun t=>by simpa only [shiftX,τ,z,Lc,eb] using lineB t)
    (by simpa only [shiftX,τ,z,Lc,ea] using ampA)
    (fun i j=>by simpa only [shiftX,τ,z,Lc,ef] using pZ i j) fprof fdot
  intro ε he
  obtain ⟨cut,HN⟩ := low ε he
  refine ⟨cut+J+U,fun t ht=>?_⟩
  have I := HN (t-(J+U)) (by omega)
  have E : τ (t-(J+U))=t := by dsimp [τ];omega
  rwa [E] at I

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
