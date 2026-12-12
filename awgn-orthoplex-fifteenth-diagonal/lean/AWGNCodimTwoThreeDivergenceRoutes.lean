import AWGNFixedNormalCompressionGeneral
import AWGNPlanarOppositeClassification
import AWGNFourCoefficientSupport
import AWGNPositiveNonacuteTripleBasis

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent codeGram matVec)

private theorem dot_planar_coordinates (x y : Fin 2→R) :
    dot x y=PlanarAux.score ⟨x 0,x 1⟩ ⟨y 0,y 1⟩ := by
  unfold dot PlanarAux.score
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  rfl

private theorem planar_gram_transfer_zero {m d : Nat} (V : Fin m→Fin d→R) (Q : Fin m→Fin 2→R)
    (D : ∀ i j,dot (Q i) (Q j)=dot (V i) (V j)) (w : Fin m→R)
    (Z : ∀ j,coordinates Q w j=0) :
    ∀ j,coordinates V w j=0 := by
  apply (AwgnFieldProjection.codeGram_kernel_iff V w).mp
  intro i
  have H := (AwgnFieldProjection.codeGram_kernel_iff Q w).mpr Z i
  change finSum (fun j=>dot (V i) (V j)* w j)=0
  change finSum (fun j=>dot (Q i) (Q j)* w j)=0 at H
  simpa only [D] using H

def PositivePairCancellation {d : Nat} (a b : Fin d→R) : Prop :=
  ∃ u v:R,0<u ∧ 0<v ∧ ∀ j,u*a j+v*b j=0

def PositiveTripleCancellation {d : Nat} (a b c : Fin d→R) : Prop :=
  ∃ u v w:R,0<u ∧ 0<v ∧ 0<w ∧ ∀ j,u*a j+v*b j+w*c j=0

set_option maxHeartbeats 5500000 in
theorem orthogonal_normal_triple_cancellation_routes {n : Nat}
    (W : Fin n→Fin (n+2)→R) (wi : CoordinateIndependent W)
    (a b c : Fin (n+2)→R) (an : ∀ i,dot (W i) a=0) (bn : ∀ i,dot (W i) b=0)
    (cn : ∀ i,dot (W i) c=0) (ap : 0<dot a a) (bp : 0<dot b b) (cp : 0<dot c c)
    (ab : dot a b≤0) (ac : dot a c≤0) (bc : dot b c≤0) :
    PositivePairCancellation a b ∨ PositivePairCancellation a c ∨ PositivePairCancellation b c ∨
      PositiveTripleCancellation a b c := by
  obtain ⟨Z,Zdot,_⟩ := fixed_normal_subspace_dot_compression W wi
  let P := fun x:Fin (n+2)→R=>PlanarAux.Point.mk (Z x 0) (Z x 1)
  have G x y (nx : ∀ i,dot (W i) x=0) : PlanarAux.score (P x) (P y)=dot x y :=
    (dot_planar_coordinates (Z x) (Z y)).symm.trans (Zdot x y nx)
  have liftPair x y (nx : ∀ i,dot (W i) x=0) (ny : ∀ i,dot (W i) y=0)
      (h : PlanarAux.OppositePlanarRays (P x) (P y)) : PositivePairCancellation x y := by
    obtain ⟨u,v,up,vp,hx,hy⟩ := h
    let V : Fin 2→Fin (n+2)→R := Fin.cases x (fun _=>y)
    let w : Fin 2→R := Fin.cases u (fun _=>v)
    have G2 (i j : Fin 2) : dot (Z (V i)) (Z (V j))=dot (V i) (V j) :=
      Zdot _ _ (Fin.cases nx (fun _=>ny) i)
    have C (j : Fin 2) : coordinates (fun i=>Z (V i)) w j=0 := by
      rw [awgn_coordinates_two]
      exact Fin.cases (motive:=fun j=>u*Z x j+v*Z y j=0)
        hx (fun i=>by have e : i=(0:Fin 1):=Subsingleton.elim _ _;subst i;exact hy) j
    refine ⟨u,v,up,vp,fun j=>?_⟩
    have J := planar_gram_transfer_zero V (fun i=>Z (V i)) G2 w C j
    rw [awgn_coordinates_two] at J
    exact J
  rcases PlanarAux.three_nonacute_nonzero_positive_span_or_opposite (P a) (P b) (P c)
    (G a a an ▸ ap) (G b b bn ▸ bp) (G c c cn ▸ cp)
    (G a b an ▸ ab) (G a c an ▸ ac) (G b c bn ▸ bc) with h|h|h|⟨_,u,v,w,up,vp,wp,hx,hy⟩
  · exact Or.inl (liftPair a b an bn h)
  · exact Or.inr (Or.inl (liftPair a c an cn h))
  · exact Or.inr (Or.inr (Or.inl (liftPair b c bn cn h)))
  · apply Or.inr; apply Or.inr; apply Or.inr
    let V : Fin 3→Fin (n+2)→R := Fin.cases a (Fin.cases b (fun _=>c))
    let s : Fin 3→R := Fin.cases u (Fin.cases v (fun _=>w))
    have G3 (i j : Fin 3) : dot (Z (V i)) (Z (V j))=dot (V i) (V j) :=
      Zdot _ _ (Fin.cases an (Fin.cases bn (fun _=>cn)) i)
    have C (j : Fin 2) : coordinates (fun i=>Z (V i)) s j=0 := by
      rw [awgn_coordinates_three]
      exact Fin.cases (motive:=fun j=>u*Z a j+v*Z b j+w*Z c j=0)
        hx (fun i=>by have e : i=(0:Fin 1):=Subsingleton.elim _ _;subst i;exact hy) j
    refine ⟨u,v,w,up,vp,wp,fun j=>?_⟩
    have J := planar_gram_transfer_zero V (fun i=>Z (V i)) G3 s C j
    rw [awgn_coordinates_three] at J
    exact J

set_option maxHeartbeats 5500000 in
theorem orthogonal_normal_dependent_family_routes {n k : Nat}
    (W : Fin n→Fin (n+2)→R) (wi : CoordinateIndependent W)
    (V : Fin k→Fin (n+2)→R)
    (vn : ∀ i j,dot (W j) (V i)=0) (vp : ∀ i,0<dot (V i) (V i))
    (vo : ∀ i j,i≠j→dot (V i) (V j)≤0) (dep : ¬CoordinateIndependent V) :
    (∃ i j,i≠j ∧ PositivePairCancellation (V i) (V j)) ∨
      (∃ i j l,i≠j ∧ i≠l ∧ j≠l ∧ PositiveTripleCancellation (V i) (V j) (V l)) := by
  by_cases tall : 3≤k
  · let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,by omega⟩
    let l : Fin k := ⟨2,by omega⟩
    have ij : i≠j := fun e=>by have G:=congrArg Fin.val e; simp [i,j] at G
    have il : i≠l := fun e=>by have G:=congrArg Fin.val e; simp [i,l] at G
    have jl : j≠l := fun e=>by have G:=congrArg Fin.val e; simp [j,l] at G
    rcases orthogonal_normal_triple_cancellation_routes W wi (V i) (V j) (V l)
      (vn i) (vn j) (vn l) (vp i) (vp j) (vp l) (vo i j ij) (vo i l il) (vo j l jl) with h|h|h|h
    · exact Or.inl ⟨i,j,ij,h⟩
    · exact Or.inl ⟨i,l,il,h⟩
    · exact Or.inl ⟨j,l,jl,h⟩
    · exact Or.inr ⟨i,j,l,ij,il,jl,h⟩
  · have S : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases S with rfl|rfl|rfl
    · exact (dep (fun _ _ j=>Fin.elim0 j)).elim
    · have E : V=(fun _=>V 0) := funext (fun j=>congrArg V (Subsingleton.elim _ _))
      exact (dep (E.symm ▸ one_row_independent_of_positive (V 0) (vp 0))).elim
    · have E : V=Fin.cases (V 0) (fun _ : Fin 1=>V 1) := by
        funext i
        exact Fin.cases (motive:=fun i=>V i=Fin.cases (V 0) (fun _ : Fin 1=>V 1) i)
          rfl (fun j=>by have e : j=(0:Fin 1):=Subsingleton.elim _ _;subst j;rfl) i
      have nZ i : ∃ j,V i j≠0 := by
        apply Classical.byContradiction
        intro notz
        have E : V i=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>notz ⟨j,e⟩))
        have h := vp i
        rw [E,AwgnFieldProjection.dot_zero_right] at h
        grind only
      have ne : (0:Fin 2)≠1 := by decide
      obtain ⟨r,rp,h⟩ := dependent_nonzero_nonacute_pair_opposed (V 0) (V 1) (nZ 0) (nZ 1) (vo 0 1 ne)
        (fun I=>dep (E.symm ▸ I))
      exact Or.inl ⟨0,1,ne,1,r,by grind only,rp,fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using h j⟩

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
