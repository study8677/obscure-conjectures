import AWGNOwnedDegenerateThreeOriginalGeometry
import AWGNOwnedDegenerateClippedFinish
import AWGNOwnedDegenerateMacroEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent dot_comm dot_coordinates IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 1800000 in
theorem weighted_degenerate_three_with_owner_frame {m n f : Nat}
    {V0 : Fin m→Fin (n+2)→R} {L} {O : OriginData V0 L} (C : IndexedRank V0 O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X0 : Nat→Fin m→Fin (n+2)→R)
    (hX : ∀ i j,RealConverges (fun t=>X0 t i j) (V0 i j)) (T : Nat→R)
    (W : Nat→Fin n→Fin (n+2)→R) (hW : ∀ t,CoordinateIndependent (W t))
    (o : Fin n→CentroidBlock m)
    (A : Fin 2→CentroidBlock m) (B : CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ab : ∀ i,A i≠B) (af : ∀ i j,A i≠F j)
    (bf : ∀ j,B≠F j)
    (am : ∀ i,A i∈centroidBlocks C) (bm : B∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (ret : CentroidBlock m→Fin (f+1))
    (ra : ∀ i,ret (A i)=0) (rb : ret B=0)
    (rf : ∀ i,ret (F i)=i.succ)
    (W0 : Fin n→Fin (n+2)→R) (wL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (s : Nat→R) (M K S G H Q : R)
    (s0 : ∀ t,0≤s t) (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q) (M0 : 0≤M)
    (sl : RealConverges s 0) (K0 : 0≤K) (ql : Q≤(2*(K+1))*S)
    (wA : Nat→Fin 2→R) (wB : Nat→R) (wAp : ∀ t i,0<wA t i) (wBp : ∀ t,0<wB t)
    (wAl : ∀ i,RealConverges (fun t=>wA t i) 0) (wBl : RealConverges wB 0)
    (va : Fin 2→Fin (n+2)→R) (vb : Fin (n+2)→R) (vf : Fin f→Fin (n+2)→R)
    (ma : ∀ i,coordSize (va i)=1) (mb : coordSize vb=1)
    (oppA : ∃ p q:R,0<p ∧ 0<q ∧ ∀ j,p*va 0 j+q*va 1 j=0)
    (cross : ∀ i,dot (va i) vb≤0)
    (aOff : dot (va 0) (va 1)≤0)
    (polA : ∀ i j,dot (va i) (vf j)≤0) (polB : ∀ j,dot vb (vf j)≤0)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    let X := centroidCodeScaled X0 T
    let N := fun t B=>centroidRawProfile (X t B)
    (∀ i j,RealConverges (fun t=>wA t i*X t (A i) j) (va i j)) →
    (∀ j,RealConverges (fun t=>wB t*X t B j) (vb j)) →
    (∀ i j,RealConverges (fun t=>X t (F i) j) (vf i j)) →
    (∀ i,RealConverges (fun t=>s t*N t (F i)) 0) →
    (∀ i,RealConverges (fun t=>s t*N t (A i)) 0) →
    RealConverges (fun t=>s t*N t B) 0 →
    (∀ i,RealConverges (fun t=>s t*N t (o i)) 0) →
    (∀ t j,(∀ i,o j≠A i)→o j≠B→N t (o j)≤M) →
    (∀ t i,dot (X t (A i)) (X t B)≤K) →
    (∀ t i j,dot (X t (A i)) (X t (F j))≤K) →
    (∀ t j,dot (X t B) (X t (F j))≤K) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (X t (o i)) (X t (o j)))) →
    (∀ t i Z,Z∈centroidBlocks C→o i≠Z→realAbs (dot (W t i) (X t Z))≤(S*s t)*(K-dot (X t (o i)) (X t Z))) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t i Z,Z∈centroidBlocks C→realAbs (dot (X t Z) (W t i))≤(Q*s t)*N t Z*N t (o i)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+1:Nat):R)*((f+1:Nat):R)-((f+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X0 t) := by
  intro X N hvA hvB hvF shrF shrA shrB shrO free upper finiteA finiteB sg sm cg cm small
  have crossAB t i : dot (X t (A i)) (X t B)≤K := upper t i
  let pack {P : Type} (a : Fin 2→P) (b : P) (z : Fin f→P) : Fin (3+f)→P :=
    fun q=>Fin.addCases (m:=3) (n:=f) (motive:=fun _=>P) (fun r=>Fin.addCases (m:=2) (n:=1) (motive:=fun _=>P) a (fun _=>b) r) z q
  have ea {P : Type} (a : Fin 2→P) (b : P) (z : Fin f→P) i :
      pack a b z (general_degenerateFirst i)=a i := by simp [pack,general_degenerateFirst,triA]
  have eb {P : Type} (a : Fin 2→P) (b : P) (z : Fin f→P) :
      pack a b z general_degenerateThird=b := by
    change pack a b z (Fin.castAdd f (Fin.natAdd 2 (0:Fin 1)))=b
    simp only [pack,Fin.addCases_left,Fin.addCases_right]
  have ef {P : Type} (a : Fin 2→P) (b : P) (z : Fin f→P) i :
      pack a b z (general_degenerateFinite i)=z i := by simp [pack,general_degenerateFinite,triF]
  have cases {p : Fin (3+f)→Prop} (a : ∀ i,p (general_degenerateFirst i))
      (b : p general_degenerateThird) (c : ∀ i,p (general_degenerateFinite i)) (i : Fin (3+f)) : p i :=
    Fin.addCases (m:=3) (n:=f) (motive:=p) (fun q=>Fin.addCases (m:=2) (n:=1)
      (motive:=fun r=>p (Fin.castAdd f r)) a (fun j=>by
        have E : j=0 := by omega
        subst j
        exact b) q) c i
  let Lc := pack A B F
  let z := fun t i=>X t (Lc i)
  let ps := fun t i=>N t (Lc i)
  let w := fun t=>pack (wA t) (wB t) (fun _=>(1:R))
  let va' := pack va vb vf
  let mass := pack (fun _=>(1:R)) (1:R) (fun i=>1+coordSize (vf i))
  have mem : ∀ i,Lc i∈centroidBlocks C :=
    cases (fun i=>by simpa only [Lc,ea] using am i) (by simpa only [Lc,eb] using bm) (fun i=>by simpa only [Lc,ef] using fm i)
  have wp t : ∀ i,0<w t i :=
    cases (fun i=>by simpa only [w,ea] using wAp t i) (by simpa only [w,eb] using wBp t)
      (fun i=>by simp only [w,ef];grind)
  have zv : ∀ i j,RealConverges (fun t=>w t i*z t i j) (va' i j) :=
    cases (fun i j=>by simpa only [w,z,Lc,va',ea] using hvA i j)
      (fun j=>by simpa only [w,z,Lc,va',eb] using hvB j)
      (fun i j=>by simpa only [w,z,Lc,va',ef,Lean.Grind.Semiring.one_mul] using hvF i j)
  have zm : ∀ i,RealConverges (fun t=>w t i*ps t i) (mass i) := by
    apply cases
    · intro i
      have P := weighted_site_profile_limit (fun t j=>X t (A j)) (fun t=>wA t i) 0 (va i) i
        (fun t=>AwgnFieldToolkit.le_of_lt (wAp t i)) (wAl i) (hvA i)
      simpa only [w,ps,Lc,mass,ea,N,siteProfile,centroidRawProfile,AwgnFieldToolkit.zero_add,ma] using P
    · have P := weighted_site_profile_limit (fun t (_ : Fin 1)=>X t B) wB 0 vb 0
        (fun t=>AwgnFieldToolkit.le_of_lt (wBp t)) wBl hvB
      simpa only [w,ps,Lc,mass,eb,N,siteProfile,centroidRawProfile,AwgnFieldToolkit.zero_add,mb] using P
    · intro i
      simpa only [w,ps,Lc,mass,ef,N,centroidRawProfile,Lean.Grind.Semiring.one_mul] using
        limit_add _ _ _ _ (limit_const (1:R)) (coord_size_general_limit _ _ (hvF i))
  have zs : ∀ i,RealConverges (fun t=>s t*ps t i) 0 :=
    cases (fun i=>by simpa only [ps,Lc,ea] using shrA i) (by simpa only [ps,Lc,eb] using shrB)
      (fun i=>by simpa only [ps,Lc,ef] using shrF i)
  have cG t i j : realAbs (axisDefect (W t) i j)≤H*(s t*N t (o i))*(s t*N t (o j)) := by
    have P := cg t i j
    grind only
  have cM t l i : realAbs (dot (z t l) (W t i))≤Q*(s t*N t (o i))*ps t l := by
    have P := cm t i (Lc l) (mem l)
    dsimp [z,ps]
    grind only
  have vC i j (ne : i≠j)
      (heavy : i=general_degenerateFirst 0 ∨ i=general_degenerateFirst 1 ∨ i=general_degenerateThird) :
      dot (va' i) (va' j)≤0 := by
    rcases heavy with h|h|h <;> subst i
    all_goals revert ne
    · refine cases (p:=fun r=>general_degenerateFirst 0≠r→dot (va' (general_degenerateFirst 0)) (va' r)≤0) ?_ ?_ ?_ j
      · intro i ni; have eq : i=0 ∨ i=1 := by omega
        rcases eq with eq|eq <;> subst i
        · exact False.elim (ni rfl)
        · simpa only [va',ea] using aOff
      · intro _;simpa only [va',ea,eb] using cross 0
      · intro i _;simpa only [va',ea,ef] using polA 0 i
    · refine cases (p:=fun r=>general_degenerateFirst 1≠r→dot (va' (general_degenerateFirst 1)) (va' r)≤0) ?_ ?_ ?_ j
      · intro i ni; have eq : i=0 ∨ i=1 := by omega
        rcases eq with eq|eq <;> subst i
        · rw [dot_comm];simpa only [va',ea] using aOff
        · exact False.elim (ni rfl)
      · intro _;simpa only [va',ea,eb] using cross 1
      · intro i _;simpa only [va',ea,ef] using polA 1 i
    · refine cases (p:=fun r=>general_degenerateThird≠r→dot (va' (general_degenerateThird)) (va' r)≤0) ?_ ?_ ?_ j
      · intro i _;rw [dot_comm];simpa only [va',ea,eb] using cross i
      · exact fun ne=>False.elim (ne rfl)
      · intro i _;simpa only [va',eb,ef] using polB i
  obtain ⟨J,JA,U,α,LA,ρ,c,a0,a1,L0,bal,aL,line,c0,ratio,bL,fL,xL,np⟩ :=
    owned_degenerate_three_geometry_original_frame W hW W0 wL (fun t i=>N t (o i)) H z w ps mass s Q
      (fun t i=>centroid_raw_profile_nonneg (X t (Lc i))) s0 Q0 wp zs zm
      (fun i=>by simp only [mass,ea];grind) (fun t i=>by simp only [w,ef]) va' zv cG cM shrO
      (fun i=>by simpa only [va',ea] using centroid_heavy_self_positive _ (ma i))
      (by simpa only [va',eb] using centroid_heavy_self_positive _ mb)
      (by simpa only [va',ea] using oppA) vC
  let τ := fun t=>((t+J)+JA)+U
  have tail (g : Nat→R) (a : R) (l : RealConverges g a) : RealConverges (fun t=>g (τ t)) a :=
    convergence_after_common_tail _ _ (convergence_after_common_tail _ _ (convergence_after_common_tail _ _ l U) JA) J
  have lA : RealConverges (fun t=>2*(Q*finSum (fun i=>α t i*N (τ t) (A i)))*s (τ t)*s (τ t)*LA t) 0 := by
    simp only [ps,Lc,ea] at aL
    have e : (fun t=>(2*Q*finSum (fun i=>α t i*N (τ t) (A i)))*s (τ t)*s (τ t)*LA t)=
       (fun t=>2*(Q*finSum (fun i=>α t i*N (τ t) (A i)))*s (τ t)*s (τ t)*LA t) := by funext t;grind only
    rwa [e] at aL
  have edge i := owned_degenerate_clipped_finite_receiver
    (fun t=>W (τ t)) (fun t=>hW (τ t)) o (fun t=>X (τ t)) A B (F i) ab (fun j=>af j i) (bf i)
    (fun Z=>Z∈centroidBlocks C) am bm (fm i) α a0 a1 LA (fun t=>s (τ t)) ρ (fun t=>wB (τ t))
    K S G H Q M c (fun t=>s0 (τ t)) (tail _ _ sl) K0 S0 G0 H0 Q0 M0 c0 L0 ql
    (fun t=>wBp (τ t)) (tail _ _ wBl) vb (vf i) (centroid_heavy_self_positive _ mb) (1+coordSize (vf i))
    (fun j=>tail _ _ (shrA j)) (tail _ _ shrB) (fun j=>tail _ _ (shrO j)) lA
    (fun t j=>by simpa only [ps,Lc,ea] using bal t j) (fun t=>free (τ t)) (fun t=>crossAB (τ t))
    (fun t j=>finiteA (τ t) j i) (fun t=>finiteB (τ t) i) (fun t=>sg (τ t)) (fun t=>sm (τ t))
    (fun t=>cg (τ t)) (fun t=>cm (τ t)) (fun t=>small (τ t))
    (fun t j=>by simpa only [z,Lc,ea,eb] using line t j)
    (fun t=>by have q := ratio t; simp only [ps,Lc,ea,eb] at q; exact AwgnFieldToolkit.le_trans q (by grind only))
    (fun j=>by simpa only [w,z,Lc,va',eb] using bL j)
    (fun j=>by simpa only [z,Lc,va',ef] using fL i j)
    (limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ (fun j=>tail _ _ (hvF i j))))
  have shiftX t D : centroidCodeScaled (fun t=>X0 (τ t)) (fun t=>T (τ t)) t D=X (τ t) D := rfl
  have low := weighted_degenerate_macro_energy C hfull reg ho (fun t=>X0 (τ t)) (fun i j=>tail _ _ (hX i j))
    (fun t=>T (τ t)) A B F am bm fm ret ra rb rf α ρ a0 a1 vf
    (fun i j=>by simpa only [va',ef] using np i j) φ φ0 φ1
    (fun i=>by simpa only [shiftX] using edge i) (fun i j=>by simpa only [shiftX] using tail _ _ (hvF i j))
  intro ε he
  obtain ⟨cut,HC⟩ := low ε he
  refine ⟨cut+J+JA+U,fun t ht=>?_⟩
  have P := HC (t-(J+JA+U)) (by omega)
  have E : τ (t-(J+JA+U))=t := by dsimp [τ];omega
  rwa [E] at P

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
