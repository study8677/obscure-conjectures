import AWGNOppositePairGeneralBalance
import AWGNOwnedMacroScoreEnvelope
import AWGNOppositeBalancedPhysicalEnergy
import AWGNFullSpanOwnedFrameClosure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum coordinates CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)

def oppAnchor {k : Nat} (i : Fin 2) : Fin (2+k) := Fin.castAdd k i
def oppResidual {k : Nat} (i : Fin k) : Fin (2+k) := Fin.natAdd 2 i

set_option maxHeartbeats 1800000 in
theorem weighted_opposite_with_owner_frame {m n k : Nat}
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+3)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (W : Nat→Fin n→Fin (n+3)→R) (hW : ∀ t,CoordinateIndependent (W t))
    (owner : Fin n→CentroidBlock m)
    (A : Fin 2→CentroidBlock m) (F : Fin k→CentroidBlock m) (disj : ∀ i j,A i≠F j)
    (am : ∀ i,A i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+1)) (ra : ∀ i,r (A i)=0) (rf : ∀ i,r (F i)=i.succ)
    (W0 : Fin n→Fin (n+3)→R) (hWl : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (s : Nat→R) (K S G H Q M : R)
    (s0 : ∀ t,0≤s t) (sl : RealConverges s 0)
    (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q) (M0 : 0≤M)
    (w : Nat→Fin 2→R) (w0 : ∀ t i,0<w t i) (wl : ∀ i,RealConverges (fun t=>w t i) 0)
    (va : Fin 2→Fin (n+3)→R) (vf : Fin k→Fin (n+3)→R) (ma : ∀ i,0<coordSize (va i))
    (opp : dot (va 1) (va 0)<0)
    (perpF : ∀ i,dot (va 0) (vf i)=0)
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
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((k-1:Nat):R)*((k-1:Nat):R)-((k-1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z prof hvA hvF shrA shrF shrW bnd free upper gsharp xsharp ysharp gcoarse xcoarse ycoarse small
  let zs : Nat→Fin (2+k)→Fin (n+3)→R := fun t=>Fin.addCases (fun i=>Z t (A i)) (fun i=>Z t (F i))
  let v : Fin (2+k)→Fin (n+3)→R := Fin.addCases va vf
  let ws : Nat→Fin (2+k)→R := fun t=>Fin.addCases (w t) (fun _ : Fin k=>(1:R))
  let ps : Nat→Fin (2+k)→R := fun t=>Fin.addCases (fun i=>prof t (A i)) (fun i=>prof t (F i))
  have al t i : zs t (oppAnchor i)=Z t (A i) := by simp [zs,oppAnchor]
  have fl t i : zs t (oppResidual i)=Z t (F i) := by simp [zs,oppResidual]
  have av i : v (oppAnchor i)=va i := by simp [v,oppAnchor]
  have fv i : v (oppResidual i)=vf i := by simp [v,oppResidual]
  have wa t i : ws t (oppAnchor i)=w t i := by simp [ws,oppAnchor]
  have pa t i : ps t (oppAnchor i)=prof t (A i) := by simp [ps,oppAnchor]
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
    have Q := weighted_site_profile_limit zs (fun t=>w t i) 0 (va i) (oppAnchor i)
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
  have yl i j : RealConverges (fun t=>w t i*Y t (oppAnchor i) j) (J.run (va i) j) := by
    simpa only [Y,E,hE,wa,av] using proj (oppAnchor i) j
  have yF i j : RealConverges (fun t=>Y t (oppResidual i) j) (J.run (vf i) j) := by
    have q := proj (oppResidual i) j
    rw [fv] at q
    simpa only [Y,E,hE,ws,oppResidual,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using q
  have pp : 0<dot (J.run (va 0)) (J.run (va 0)) := by
    rw [J.dot_preserve]
    have g := AwgnFieldProjection.dot_self_nonneg (va 0)
    by_cases H : dot (va 0) (va 0)=0
    · have M := AwgnFieldProjection.dot_self_eq_zero _ H
      have P := ma 0
      rw [funext M] at P
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at P
      grind only
    · grind only
  obtain ⟨N,α,LA,α0,α1,la0,bal,cancel,lb⟩ := normalized_opposite_pair_balance_general
    (fun t i=>Y t (oppAnchor i)) w (fun t i=>prof t (A i)) s Q
    (fun _ _=>centroid_raw_profile_nonneg _) s0 Q0 (fun i=>J.run (va i)) (fun i=>coordSize (va i)) ma
    pp (by rw [J.dot_preserve];exact opp) yl wnA shrA
  have sh (g : Nat→R) (a : R) (h : RealConverges g a) :=
    convergence_after_common_tail _ _ h N
  let U := fun t=>coordinates (fun i=>Z (t+N) (A i)) (α t)
  let P := fun t=>orthogonalResidual (E (t+N)) (hE (t+N)) (J.run (U t))
  have Pbal t : P t=coordinates (fun i=>Y (t+N) (oppAnchor i)) (α t) := by
    unfold P U
    rw [fixed_orthogonal_map_coordinates,weighted_projection_residual_commute]
    simp only [Y,al]
  let p := fun t j=>w (t+N) 0*Y (t+N) (oppAnchor 0) j
  have ortho t : dot (p t) (P t)=0 := by rw [dot_comm,Pbal];exact cancel t
  have PA t i : dot (E (t+N) i) (P t)=0 := orthogonal_residual_spec _ _ _ _
  have epshift : RealConverges (fun t=>s (t+N)*s (t+N)*(2*(Q*finSum (fun i=>α t i*prof (t+N) (A i))))*LA t) 0 := by
    have ee : (fun t=>2*Q*finSum (fun i=>α t i*prof (t+N) (A i))*s (t+N)*s (t+N)*LA t)=
        (fun t=>s (t+N)*s (t+N)*(2*(Q*finSum (fun i=>α t i*prof (t+N) (A i))))*LA t) := by
      funext t;grind only
    rwa [←ee]
  obtain ⟨a,b,al',bl',a0,b0,uc,err⟩ :=
    owned_macro_score_envelope (fun t=>Z (t+N)) (fun t=>W (t+N)) (fun t=>hW (t+N)) owner A F disj
      α LA (fun t=>s (t+N)) M K S G H Q (fun t=>s0 (t+N)) (sh _ _ sl)
      S0 G0 H0 Q0 la0 M0 α0 α1 (fun i=>sh _ _ (shrA i)) epshift bal
      (fun t=>bnd (t+N)) (fun t=>free (t+N)) (fun t=>upper (t+N))
      (fun t=>gsharp (t+N)) (fun t=>xsharp (t+N)) (fun t=>ysharp (t+N))
      (fun t=>gcoarse (t+N)) (fun t=>xcoarse (t+N)) (fun t=>ycoarse (t+N)) (fun t=>small (t+N))
  have eqErr t i :
      dot (orthogonalResidual (W (t+N)) (hW (t+N)) (U t))
        (orthogonalResidual (W (t+N)) (hW (t+N)) (Z (t+N) (F i))) =
      dot (P t) (Y (t+N) (oppResidual i)) := by
    rw [←J.dot_preserve]
    unfold P Y
    rw [fixed_map_preserves_residual,fixed_map_preserves_residual,fl]
  have low := opposite_balanced_macro_energy (f:=n) (d:=1) C hfull reg ho
    (fun t=>X (t+N)) (fun i j=>sh _ _ (hX i j)) (fun t=>T (t+N))
    A F am fm r ra rf α α0 α1 J (fun t=>E (t+N)) (fun i j=>sh _ _ (cJ i j))
    P p (fun t i=>Y (t+N) (oppResidual i))
    (J.run (va 0)) (fun i=>J.run (vf i)) (fun j=>sh _ _ (yl 0 j)) pp ortho
    (fun i=>by rw [J.dot_preserve];exact perpF i) PA
    (fun i=>by simpa only [av] using no (oppAnchor 0) i)
    (fun j i=>by simpa only [fv] using no (oppResidual j) i)
    (fun i j=>sh _ _ (yF i j)) (fun i j=>sh _ _ (J.preserves_limits _ _ (hvF i) j))
    a b K al' bl' a0 b0 φ φ0 φ1 uc (fun t i=>by rw [←eqErr];exact err t i)
  intro ε he
  obtain ⟨B,HB⟩ := low ε he
  refine ⟨B+N,fun t ht=>?_⟩
  have h := HB (t-N) (by omega)
  have E' : t-N+N=t := by omega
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
