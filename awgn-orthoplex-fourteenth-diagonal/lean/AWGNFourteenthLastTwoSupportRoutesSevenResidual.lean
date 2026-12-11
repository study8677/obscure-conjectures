import AWGNFourteenthLowGuardedGlobalSupportSevenResidual
import AWGNFourteenthTwoGuardPredicates
import AWGNFourCoefficientSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

def FourteenthLowFamilyLabelsSevenResidual.one_macro_one_guard {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) {Z : Nat→CentroidBlock m→Fin (n+7)→R}
    {s : Nat→R} {K : R} (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) : Prop :=
  ∃ (i j : Fin B.q) (d e : Fin B.b) (r : R),i≠j ∧ d≠e ∧ (P.cov i).pk.weight=0 ∧
    0<r ∧ ∀ u,(P.cov i).pk.val u+r*v (B.D d) u=0

def FourteenthLowFamilyLabelsSevenResidual.two_macros_one_guard {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) {Z : Nat→CentroidBlock m→Fin (n+7)→R}
    {s : Nat→R} {K : R} (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) : Prop :=
  ∃ (i j : Fin B.q) (d e : Fin B.b) (r c : R),i≠j ∧ d≠e ∧ (P.cov i).pk.weight=0 ∧
    (P.cov j).pk.weight=0 ∧ 0<r ∧ 0<c ∧
    ∀ u,(P.cov i).pk.val u+r*(P.cov j).pk.val u+c*v (B.D d) u=0

private theorem cast_two_coordinatesSevenResidual {b N : Nat} (hb : b=2) (V : Fin b→Fin N→R) (c : Fin b→R) (u : Fin N) :
    coordinates V c u=c (Fin.cast hb.symm 0)*V (Fin.cast hb.symm 0) u+
      c (Fin.cast hb.symm 1)*V (Fin.cast hb.symm 1) u := by
  subst b
  exact awgn_coordinates_two V c u

private theorem cast_two_coverSevenResidual {b : Nat} (h : b=2) (i : Fin b) :
    i=Fin.cast h.symm 0 ∨ i=Fin.cast h.symm 1 := by
  subst b
  exact two_polar_label_covers 0 i

private theorem cast_two_distinctSevenResidual {b : Nat} (h : b=2) :
    (Fin.cast h.symm 0)≠(Fin.cast h.symm 1) := by
  subst b
  decide

set_option maxHeartbeats 32000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.last_two_support_routes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=2)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (full : ¬B.full_guards_single_macro P)
    (opp : ¬B.opposed_two_macros P) (four : ¬B.last_four_positive P) :
    B.one_macro_one_guard P ∨ B.two_macros_one_guard P := by
  classical
  obtain ⟨g,a,g0,a0,apos,aw,rel⟩ := B.guarded_global_active_support P dep
  let i := Fin.cast hq.symm (0:Fin 2)
  let j := Fin.cast hq.symm (1:Fin 2)
  let d := Fin.cast hb.symm (0:Fin 2)
  let e := Fin.cast hb.symm (1:Fin 2)
  let p := fun k=>(P.cov k).pk
  let x := fun k=>(p k).val
  let V := fun k=>v (B.D k)
  have ij : i≠j := cast_two_distinctSevenResidual hq
  have de : d≠e := cast_two_distinctSevenResidual hb
  let U := fun t k=>coordinates (fun u=>Z t (B.A k u)) ((p k).α t)
  let Q := fun t k=>orthogonalResidual (fun u=>P.W t ((p k).p u)) ((p k).h t) (U t k)
  let w := fun t k=>compactSiteWeight (fun _ : Fin 1=>Q t k) 0
  let inv := fun t k=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D k)) 0
  have mD k l (z : (p k).weight=0) : dot (x k) (V l)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t k) (fun t=>Z t (B.D l)) (fun t=>w t k) (fun t=>inv t l) K 0 0
      (x k) (V l) (covering_simplex_external_relative (p k) _ (B.dm l) (B.da l k))
      (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)) (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (z ▸ (p k).weightL) (B.dz l ▸ P.iw _ (B.dm l)) (by rw [AwgnFieldToolkit.zero_mul])
      (p k).valL (P.iv _ (B.dm l))
  have packed : CoordinateIndependent (Fin.cases (V d) (fun _ : Fin 1=>V e)) := by
    intro c cz l
    let c' : Fin B.b→R := fun z=>c (Fin.cast hb z)
    have Q u : coordinates V c' u=0 := by
      have H := cz u
      change coordinates (Fin.cases (V d) (fun _ : Fin 1=>V e)) c u=0 at H
      rw [awgn_coordinates_two] at H
      rw [cast_two_coordinatesSevenResidual hb]
      have D0 : Fin.cast hb d=0 := Fin.ext rfl
      have E0 : Fin.cast hb e=1 := Fin.ext rfl
      change c (Fin.cast hb d)*V d u+c (Fin.cast hb e)*V e u=0
      rw [D0,E0]
      exact H
    have Q' := B.dd c' Q (Fin.cast hb.symm l)
    have id' : Fin.cast hb (Fin.cast hb.symm l)=l := Fin.ext rfl
    change c (Fin.cast hb (Fin.cast hb.symm l))=0 at Q'
    rwa [id'] at Q'
  have single (k l : Fin B.q) (kl : k≠l) (kz : (p k).weight=0)
      (a b : R) (a0 : 0≤a) (b0 : 0≤b)
      (rel : ∀ u,x k u+a*V d u+b*V e u=0) : B.one_macro_one_guard P := by
    by_cases ap : 0<a
    · by_cases bp : 0<b
      · let c : Fin B.b→R := fun z=>if z=d then a else b
        have cp u : 0<c u := by dsimp [c];split <;> assumption
        exfalso
        apply full
        refine ⟨k,l,c,kl,kz,cp,?_⟩
        funext u
        rw [cast_two_coordinatesSevenResidual hb]
        have T := rel u
        have D : c d=a := by simp [c]
        have E : c e=b := by simp [c,Ne.symm de]
        change x k u= -(c d*V d u+c e*V e u)
        rw [D,E]
        exact awgn_add_eq_zero_negative _ _ (awgn_add_three_regroup _ _ _ T)
      · have bz : b=0 := by grind only
        refine ⟨k,l,d,e,a,kl,de,kz,ap,?_⟩
        intro u
        have T := rel u
        rwa [bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at T
    · have az : a=0 := by grind only
      by_cases bp : 0<b
      · refine ⟨k,l,e,d,b,kl,Ne.symm de,kz,bp,?_⟩
        intro u
        have T := rel u
        rwa [az,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at T
      · have bz : b=0 := by grind only
        obtain ⟨u,un⟩ := physical_covering_val_nonzero_of_weight_zero (p k) kz
        have T := rel u
        rw [az,bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,
          AwgnFieldToolkit.add_zero,AwgnFieldToolkit.add_zero] at T
        exact False.elim (un T)
  have nzdiv (a b : R) (a0 : 0≤a) (bp : 0<b) : 0≤a/b := by
    by_cases ap : 0<a
    · exact AwgnFieldToolkit.le_of_lt (dual_positive_quantities_nonzero _ _ ap bp).2.2.2
    · have az : a=0 := by grind only
      rw [az,awgn_div_zero_num _ bp]
      exact AwgnFieldToolkit.le_refl
  have E u : a i*x i u+a j*x j u+g d*V d u+g e*V e u=0 := by
    have H := rel u
    rw [cast_two_coordinatesSevenResidual hb,cast_two_coordinatesSevenResidual hq] at H
    change (g d*V d u+g e*V e u)+(a i*x i u+a j*x j u)=0 at H
    grind only
  by_cases ai : 0<a i
  · by_cases aj : 0<a j
    · by_cases ji : CoordinateIndependent (Fin.cases (x j) (Fin.cases (V d) (fun _ : Fin 1=>V e)))
      · let r := a j/a i
        let b := g d/a i
        let c := g e/a i
        have rp : 0<r := (dual_positive_quantities_nonzero _ _ aj ai).2.2.2
        have H u : x i u+r*x j u+b*V d u+c*V e u=0 :=
          awgn_normalize_quad _ _ _ _ _ _ _ _ ai (E u)
        by_cases dp : 0<g d
        · have bp : 0<b := (dual_positive_quantities_nonzero _ _ dp ai).2.2.2
          by_cases ep : 0<g e
          · exact False.elim (four ⟨i,j,d,e,r,b,c,ij,de,aw i ai,aw j aj,rp,bp,
              (dual_positive_quantities_nonzero _ _ ep ai).2.2.2,H,ji⟩)
          · have ez : g e=0 := by have t:=g0 e;grind only
            have cz : c=0 := by dsimp [c];rw [ez,awgn_div_zero_num _ ai]
            refine Or.inr ⟨i,j,d,e,r,b,ij,de,aw i ai,aw j aj,rp,bp,?_⟩
            intro u
            have T:=H u
            rwa [cz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at T
        · have dz : g d=0 := by have t:=g0 d;grind only
          have bz : b=0 := by dsimp [b];rw [dz,awgn_div_zero_num _ ai]
          by_cases ep : 0<g e
          · refine Or.inr ⟨i,j,e,d,r,c,ij,Ne.symm de,aw i ai,aw j aj,rp,
              (dual_positive_quantities_nonzero _ _ ep ai).2.2.2,?_⟩
            intro u
            have T:=H u
            rwa [bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at T
          · have ez : g e=0 := by have t:=g0 e;grind only
            have cz : c=0 := by dsimp [c];rw [ez,awgn_div_zero_num _ ai]
            apply False.elim
            apply opp
            refine ⟨i,j,r,ij,aw i ai,aw j aj,rp,?_⟩
            intro u
            have T:=H u
            rwa [bz,cz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,
              AwgnFieldToolkit.add_zero,AwgnFieldToolkit.add_zero] at T
      · obtain ⟨b,c,b0,c0,H⟩ := awgn_dependent_macro_two_guards _ _ _
          (mD j d (aw j aj)) (mD j e (aw j aj)) (B.doff d e de) packed ji
        exact Or.inl (single j i (Ne.symm ij) (aw j aj) b c b0 c0 H)
    · have az : a j=0 := by have t:=a0 j;grind only
      refine Or.inl (single i j ij (aw i ai) (g d/a i) (g e/a i) (nzdiv _ _ (g0 d) ai) (nzdiv _ _ (g0 e) ai) ?_)
      intro u
      have T := awgn_normalize_quad _ _ _ _ _ _ _ _ ai (E u)
      rwa [az,awgn_div_zero_num _ ai,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at T
  · have az : a i=0 := by have t:=a0 i;grind only
    obtain ⟨k,kp⟩ := apos
    have aj : 0<a j := by
      rcases cast_two_coverSevenResidual hq k with k0|k1
      · change k=i at k0
        rw [k0] at kp
        exact False.elim (ai kp)
      · change k=j at k1
        rwa [k1] at kp
    refine Or.inl (single j i (Ne.symm ij) (aw j aj) (g d/a j) (g e/a j) (nzdiv _ _ (g0 d) aj) (nzdiv _ _ (g0 e) aj) ?_)
    intro u
    have H : a j*x j u+a i*x i u+g d*V d u+g e*V e u=0 := by have T := E u;grind only
    have T := awgn_normalize_quad _ _ _ _ _ _ _ _ aj H
    rwa [az,awgn_div_zero_num _ aj,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at T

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
