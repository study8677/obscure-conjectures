import AWGNNormalCodimThreeCircuitPolarZero
import AWGNMinimalNonacutePositiveCircuit
import AWGNTenthLowDependentPositiveSupportSixResidual
import AWGNSimplexFamilyCompactPairGeometry
import AWGNNormalCircuitExcessGuardBudget
import AWGNPhysicalPairSingletonOwnerUnion

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 18000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_guarded_active_circuit {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (ha : B.a=3)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    ∃ (z : Nat) (E : Fin z→Fin B.q),Function.Injective E ∧ (∀ i,(P.cov (E i)).pk.weight=0) ∧
    let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
    ∃ (a : Nat) (I : Fin (a+1)→Fin (B.b+z)) (c : Fin (a+1)→R),
      1≤a ∧ a≤3 ∧ Function.Injective I ∧ (∀ i,0<c i) ∧ coordinates (fun i=>D (I i)) c=(fun _=>0) ∧
      (∀ i,CoordinateIndependent (fun j=>D (I (omitFamilyIndex i j)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (D (I i)) (D j)=0) ∧
      (∀ (g : Nat) (G : Fin g→Fin B.b),Function.Injective G→
        (∀ i j,I i≠Fin.castAdd z (G j))→a+g≤3) ∧
      (a=3→(∀ j,∃ i,I i=j) ∧
        (∀ k,(∀ i j,I i=Fin.natAdd B.b j→E j≠k)→(P.cov k).pk.val=(fun _=>0)) ∧
        (∀ k,y k=(fun _=>0))) := by
  classical
  obtain ⟨z,E,Ei,Ez,dep⟩ := dep
  let pk := fun i=>(P.cov i).pk
  let V := fun i=>v (B.D i)
  let U := fun t i=>coordinates (fun j=>Z t (B.A i j)) ((pk i).α t)
  let Q := fun t i=>orthogonalResidual (fun j=>P.W t ((pk i).p j)) ((pk i).h t) (U t i)
  let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>Q t i) 0
  let u := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D i)) 0
  let X := fun i=>(pk (E i)).val
  have wL i : RealConverges (fun t=>w t (E i)) 0 := by
    simpa only [Ez i,id,pk] using (pk (E i)).weightL
  have xl i j : RealConverges (fun t=>w t (E i)*Q t (E i) j) (X i j) := (pk (E i)).valL j
  have mix i j : dot (V i) (X j)≤0 := by
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive _ (fun t=>Q t (E j)) (fun t=>Z t (B.D i))
      (fun t=>w t (E j)) (fun t=>u t i) K 0 0 (X j) (V i)
      (covering_simplex_external_relative (pk (E j)) _ (B.dm i) (B.da i (E j)))
      (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _))
      (wL j) (by simpa only [B.dz] using P.iw _ (B.dm i)) (by rw [AwgnFieldToolkit.zero_mul])
      (xl j) (fun l=>P.iv _ (B.dm i) l)
  have cross i j (ne : i≠j) : dot (X i) (X j)≤0 := by
    exact normalized_relative_pair_score_nonpositive _ (fun t=>Q t (E i)) (fun t=>Q t (E j))
      (fun t=>w t (E i)) (fun t=>w t (E j)) K 0 0 (X i) (X j)
      (covering_simplex_relative_cross (pk (E i)) (pk (E j)) (B.am (E j))
        (B.dis (E j) (E i) (fun e=>ne (Ei e.symm))) P.frame.2.1)
      (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (compact_weight_positive _ _))
      (wL i) (wL j) (by rw [AwgnFieldToolkit.zero_mul]) (xl i) (xl j)
  let D := joinVectors V X
  have off i j (ne : i≠j) : dot (D i) (D j)≤0 := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→dot (D i) (D j)≤0) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.castAdd z i≠j→dot (D (Fin.castAdd z i)) (D j)≤0) ?_ ?_ j
      · intro j n
        simpa only [D,V,joinVectors,Fin.addCases_left] using B.doff i j (fun e=>n (congrArg (Fin.castAdd z) e))
      · intro j _
        simpa only [D,joinVectors,Fin.addCases_left,Fin.addCases_right] using mix i j
    · intro i
      refine Fin.addCases (motive:=fun j=>Fin.natAdd B.b i≠j→dot (D (Fin.natAdd B.b i)) (D j)≤0) ?_ ?_ j
      · intro j _
        simpa only [D,joinVectors,Fin.addCases_left,Fin.addCases_right,dot_comm] using mix j i
      · intro j ne
        simpa only [D,joinVectors,Fin.addCases_right] using cross i j (fun e=>ne (congrArg (Fin.natAdd B.b) e))
  let ix := fun i : Fin 3=>B.pick (Fin.cast ha.symm i)
  let O := fun i=>v (B.A (ix i).1 (ix i).2)
  have oi : CoordinateIndependent O := independent_rows_cast ha.symm _ B.ei
  let good := fun X=>X∈base
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz ix id
    (fun t=>Nat.lt_succ_self t) pk y yl P.iw P.iv
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have normal D (dg : good D) i : dot (P.W0 i) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
  have ow i j : dot (P.W0 i) (O j)=0 := normal _ (B.am (ix j).1 (ix j).2) i
  let W := joinVectors P.W0 O
  have WI : CoordinateIndependent W := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 oi ow
  have dw i j : dot (P.W0 j) (D i)=0 := Fin.addCases (motive:=fun i=>dot (P.W0 j) (D i)=0)
    (fun a=>by simpa only [D,V,joinVectors,Fin.addCases_left] using normal _ (B.dm a) j)
    (fun a=>by simpa only [D,X,joinVectors,Fin.addCases_right] using (pk (E a)).Wval j) i
  have dO i j : dot (O j) (D i)=0 := Fin.addCases (motive:=fun i=>dot (O j) (D i)=0)
    (fun a=>by simpa only [O,D,V,joinVectors,Fin.addCases_left] using B.ed (ix j).1 (ix j).2 a)
    (fun a=>by simpa only [O,D,X,joinVectors,Fin.addCases_right,Fin.addCases_left] using geom.2.1 j (Fin.castAdd f (E a))) i
  have dW i j : dot (W j) (D i)=0 := Fin.addCases (motive:=fun j=>dot (W j) (D i)=0)
    (fun b=>by simpa only [W,joinVectors,Fin.addCases_left] using dw i b)
    (fun b=>by simpa only [W,joinVectors,Fin.addCases_right] using dO i b) j
  have vn (a : Fin B.b) : ∃ j,V a j≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin B.b→R := fun j=>if j=a then 1 else 0
    have Z l : coordinates V c l=0 := by
      change finSum (fun j=>c j*V j l)=0
      have eq : (fun j=>c j*V j l)=(fun _=>0) := by
        funext j
        by_cases e : j=a
        · subst j
          have ze : V a l=0 := by
            apply Classical.byContradiction
            exact fun e=>no ⟨l,e⟩
          rw [ze,AwgnFieldToolkit.mul_zero]
        · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
      rw [eq,AwgnFieldProjection.finSum_zero]
    have C := B.dd c Z a
    simp only [c,ite_true] at C
    grind only
  have dn i : ∃ j,D i j≠0 := Fin.addCases (motive:=fun i=>∃ j,D i j≠0)
    (fun i=>by simpa only [D,joinVectors,Fin.addCases_left] using vn i)
    (fun i=>by simpa only [D,X,joinVectors,Fin.addCases_right] using physical_covering_val_nonzero_of_weight_zero (pk (E i)) (Ez i)) i
  obtain ⟨a,I,c,al,ah,Ii,cpos,cz,bi⟩ := minimal_nonacute_positive_circuit_in_normal_codim_three (n:=n+3) W WI D dW dn off dep
  have out j (jn : ∀ i,I i≠j) i : dot (D (I i)) (D j)=0 :=
    positive_dependency_polar_is_orthogonal (fun i=>D (I i)) c cpos cz (D j) (fun i=>off (I i) j (jn i)) i
  refine ⟨z,E,Ei,Ez,a,I,c,al,ah,Ii,cpos,cz,bi,out,?_,?_⟩
  · intro g G GI gee
    let T := fun j=>D (Fin.castAdd z (G j))
    have ti : CoordinateIndependent T := by
      simpa only [T,D,V,joinVectors,Fin.addCases_left] using
        independent_injective_owner_subframe (fun j=>v (B.D j)) B.dd G (fun _ _ e=>GI e)
    exact normal_circuit_spare_independent_rows_budget (n:=n+3) (d:=3) W WI
      (fun i=>D (I i)) (fun i j=>dW (I i) j) c cpos cz (bi 0) T
      (fun i j=>dW (Fin.castAdd z (G i)) j) ti (fun i j=>off (I i) _ (gee i j))
  intro whole
  subst a
  let zero := full_normal_codim_three_circuit_polar_zero (n:=n+3) W WI (fun j=>D (I j)) (fun i j=>dW (I i) j) c cpos cz (bi 0)
  have gp k j : dot (V k) (pk j).val≤0 := by
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive _ (fun t=>Q t j) (fun t=>Z t (B.D k))
      (fun t=>w t j) (fun t=>u t k) K (pk j).weight 0 (pk j).val (V k)
      (covering_simplex_external_relative (pk j) _ (B.dm k) (B.da k j))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (pk j).weightL (B.dz k ▸ P.iw _ (B.dm k)) (by rw [AwgnFieldToolkit.mul_zero])
      ((pk j).valL) (fun l=>P.iv _ (B.dm k) l)
  have yp k j : dot (V k) (y j)≤0 := projected_polar_from_diverging_anchor (fun t=>Z t (B.D k))
    (fun t=>Z t (B.F j)) (fun t=>u t k) _ _ K
    (fun _=>le_of_lt (compact_weight_positive _ _)) (B.dz k ▸ P.iw _ (B.dm k)) (P.iv _ (B.dm k)) (yl j)
    (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm k) (B.fm j) (B.df k j))
  have rp k j (kj : E k≠j) : dot (X k) (pk j).val≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t (E k)) (fun t=>Q t j)
      (fun t=>w t (E k)) (fun t=>w t j) K 0 (pk j).weight (X k) (pk j).val
      (covering_simplex_relative_cross (pk (E k)) (pk j) (B.am j) (B.dis j (E k) (Ne.symm kj)) P.frame.2.1)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (wL k) (pk j).weightL (by rw [AwgnFieldToolkit.zero_mul]) (xl k) (pk j).valL
  have ry k j : dot (X k) (y j)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t (E k)) (fun t=>Z t (B.F j))
      (fun t=>w t (E k)) (fun _=>1) K 0 1 (X k) (y j)
      (covering_simplex_external_relative (pk (E k)) _ (B.fm j) (B.fa j (E k)))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (wL k) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) (xl k)
      (fun l=>by simpa only [Lean.Grind.Semiring.one_mul] using yl j l)
  have wn (x : Fin (n+6)→R) (w : ∀ i,dot (P.W0 i) x=0) (e : ∀ i,dot (O i) x=0) j : dot (W j) x=0 :=
    Fin.addCases (motive:=fun j=>dot (W j) x=0)
      (fun j=>by simpa only [W,joinVectors,Fin.addCases_left] using w j)
      (fun j=>by simpa only [W,joinVectors,Fin.addCases_right] using e j) j
  refine ⟨?_,?_,?_⟩
  · intro j
    apply Classical.byContradiction
    intro ng
    have x0 := zero (D j) (dW j) (fun i=>off _ _ (fun e=>ng ⟨i,e⟩))
    obtain ⟨k,ne⟩ := dn j
    exact ne (congrFun x0 k)
  · intro k other
    apply zero (pk k).val (wn _ (pk k).Wval (fun i=>by simpa only [O,Fin.addCases_left] using geom.2.1 i (Fin.castAdd f k)))
    intro i
    have nr : ∀ a : Fin (B.b+z),I i=a→dot (D a) (pk k).val≤0 := by
      intro a
      refine Fin.addCases (motive:=fun a=>I i=a→dot (D a) (pk k).val≤0) ?_ ?_ a
      · intro r _;simpa only [D,joinVectors,Fin.addCases_left] using gp r k
      · intro r e;simpa only [D,joinVectors,Fin.addCases_right] using rp r k (other i r e)
    exact nr (I i) rfl
  · intro k
    apply zero (y k) (wn _ (fun i=>geo.2.2 _ (B.fm k) _ (yl k) i)
      (fun i=>by simpa only [O,Fin.addCases_right] using geom.2.1 i (Fin.natAdd B.q k)))
    intro i
    refine Fin.addCases (motive:=fun j=>dot (D j) (y k)≤0) ?_ ?_ (I i)
    · intro a;simpa only [D,joinVectors,Fin.addCases_left] using yp a k
    · intro a;simpa only [D,joinVectors,Fin.addCases_right] using ry a k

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
