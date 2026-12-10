import AWGNAntipodalPairAlgebra

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec finSum_partition finSum_succ finSum_zero_size)
open PlanarAux (Point score edgeScore Edge)

theorem pair_limit_orthogonal {r d : Nat}
    (x y : Nat→Fin r→Fin d→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (hT0 : ∀ n,0<T n)
    (hu : ∀ n i,dot (x n i) (x n i)=dot (y n i) (y n i))
    (cap : ∀ n i j,i≠j→
      (T n*T n)*dot (x n i) (x n j)≤K ∧ (T n*T n)*dot (x n i) (y n j)≤K ∧
      (T n*T n)*dot (y n i) (x n j)≤K ∧ (T n*T n)*dot (y n i) (y n j)≤K)
    (v a : Fin r→Fin d→R)
    (hv : ∀ i k,RealConverges (fun n=>T n*pairCenter (x n i) (y n i) k) (v i k))
    (ha : ∀ j k,RealConverges (fun n=>pairAxis (x n j) (y n j) k) (a j k)) :
    ∀ i j,dot (v i) (a j)=0 := by
  intro i j
  let c := fun n i=>pairCenter (x n i) (y n i)
  let b := fun n i=>pairAxis (x n i) (y n i)
  let w := fun n i k=>T n*c n i k
  let f := fun n=>dot (w n i) (b n j)
  have H := limit_dot (fun n=>w n i) (fun n=>b n j) (v i) (a j) (hv i) (ha j)
  have hf : RealConverges f 0 := by
    by_cases E : i=j
    · subst j
      have P : f=fun _=>0 := by
        funext n
        dsimp [f,w,b,c]
        rw [dot_scale_left_real,paired_center_self_axis _ _ (hu n i),AwgnFieldToolkit.mul_zero]
      rw [P]
      exact limit_const 0
    · have hCd := limit_dot (fun n=>w n i) (fun n=>w n j) (v i) (v j) (hv i) (hv j)
      obtain ⟨B,hB,N,hN⟩ := eventual_bound _ _ hCd
      intro ε hε
      have epsne : ε≠0 := by grind
      obtain ⟨Z,hZ⟩ := hT ((K+B)/ε)
      refine ⟨Z+N,fun n hn=>?_⟩
      have G := hZ n (by omega)
      have G' := AwgnFieldToolkit.mul_pos hε (show 0<T n-(K+B)/ε by grind)
      have Eq := AwgnFieldToolkit.div_mul_cancel (a:=K+B) epsne
      have t1 : K+B<ε*T n := by grind
      obtain ⟨X,Y,W,F⟩ := cap n i j E
      obtain ⟨_,M,_,_⟩ := sharp_center_axis_and_axis_axis_cap
        (x n i) (y n i) (x n j) (y n j) (T n*T n) K X Y W F
      have C := (hN n (by omega)).1
      change -B≤dot (w n i) (w n j) at C
      dsimp [w] at C
      rw [dot_scale_left_real,dot_scale_right_real] at C
      have FF : f n=T n*dot (c n i) (b n j) := by
        dsimp [f,w]
        rw [dot_scale_left_real]
      have TT : 0<T n := hT0 n
      change f n-0<ε ∧ 0-f n<ε
      change -(K-(T n*T n)*dot (c n i) (c n j))≤(T n*T n)*dot (c n i) (b n j) ∧
        (T n*T n)*dot (c n i) (b n j)≤K-(T n*T n)*dot (c n i) (c n j) at M
      have FFE : f n*T n=(T n*T n)*dot (c n i) (b n j) := by rw [FF];grind
      have CC : -B≤(T n*T n)*dot (c n i) (c n j) := by
        have E : (T n*T n)*dot (c n i) (c n j)=T n*(T n*dot (c n i) (c n j)) := by grind
        rw [E]
        exact C
      have MP := M.2
      have MN := M.1
      rw [←FFE] at MP MN
      have MP' : f n*T n≤K+B := by grind
      have MN' : -(K+B)≤f n*T n := by grind
      clear M MP MN C FF FFE X Y W F
      constructor
      · by_cases J : f n-0<ε
        · exact J
        · have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
              (show ε≤f n by grind) (AwgnFieldToolkit.le_of_lt TT)
          grind
      · by_cases J : 0-f n<ε
        · exact J
        · have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_right
              (show f n≤-ε by grind) (AwgnFieldToolkit.le_of_lt TT)
          grind
  exact limit_unique _ _ _ H hf

def normalPoint (v : Fin (5+2)→R) : Point :=
  ⟨v (Fin.natAdd 5 (0:Fin 2)),v (Fin.natAdd 5 (1:Fin 2))⟩

theorem normal_point_score {v w : Fin (5+2)→R}
    (hv : ∀ i : Fin 5, v (Fin.castAdd 2 i)=0) :
    dot v w=score (normalPoint v) (normalPoint w) := by
  unfold dot
  rw [finSum_partition]
  have H : (fun i : Fin 5=>v (Fin.castAdd 2 i)*w (Fin.castAdd 2 i))=fun _=>0 := by
    funext i
    rw [hv i,AwgnFieldToolkit.zero_mul]
  rw [H,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  rw [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
  rfl

theorem bounded_planar_centroids_three_selected
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (hT0 : ∀ n,0<T n)
    (hu : ∀ n i,dot (x n i) (x n i)=dot (y n i) (y n i))
    (cap : ∀ n i j,i≠j→
      (T n*T n)*dot (x n i) (x n j)≤K ∧ (T n*T n)*dot (x n i) (y n j)≤K ∧
      (T n*T n)*dot (y n i) (x n j)≤K ∧ (T n*T n)*dot (y n i) (y n j)≤K)
    (v : Fin 5→Fin (5+2)→R)
    (hv : ∀ i k,RealConverges (fun n=>T n*pairCenter (x n i) (y n i) k) (v i k))
    (ha : ∀ j k, RealConverges (fun n=>pairAxis (x n j) (y n j) k)
      (basisVec (Fin.castAdd 2 j) k)) :
    ∃ e f g : Edge, e≠f ∧ e≠g ∧ f≠g ∧
      ∀ ε:R,0<ε→∃ N,∀ n,N≤n→
        -ε≤(T n*T n)*
          (dot (pairCenter (x n e.val.1) (y n e.val.1)) (pairCenter (x n e.val.2) (y n e.val.2))+
           dot (pairCenter (x n f.val.1) (y n f.val.1)) (pairCenter (x n f.val.2) (y n f.val.2))+
           dot (pairCenter (x n g.val.1) (y n g.val.1)) (pairCenter (x n g.val.2) (y n g.val.2))) := by
  have H := pair_limit_orthogonal x y T K hT hT0 hu cap v
    (fun j=>basisVec (Fin.castAdd 2 j)) hv ha
  have V (i j : Fin 5) : v i (Fin.castAdd 2 j)=0 := by
    have G := H i j
    rwa [basis_dot] at G
  obtain ⟨e,f,g,ef,eg,fg,S⟩ := PlanarAux.planar_five_select (fun i=>normalPoint (v i))
  refine ⟨e,f,g,ef,eg,fg,?_⟩
  let C := fun (n : Nat) (i : Fin 5)=>pairCenter (x n i) (y n i)
  let Z := fun (a : Edge) n=>(T n*T n)*dot (C n a.val.1) (C n a.val.2)
  let A := fun (a : Edge)=>dot (v a.val.1) (v a.val.2)
  have l (a : Edge) : RealConverges (Z a) (A a) := by
    have G := limit_dot (fun n k=>T n*C n a.val.1 k) (fun n k=>T n*C n a.val.2 k)
      (v a.val.1) (v a.val.2) (hv a.val.1) (hv a.val.2)
    have E : (fun n=>dot (fun k=>T n*C n a.val.1 k) (fun k=>T n*C n a.val.2 k))=Z a := by
      funext n
      dsimp [Z]
      rw [dot_scale_left_real,dot_scale_right_real]
      grind
    rwa [E] at G
  have hp : 0≤A e + A f + A g := by
    dsimp only [A]
    rw [normal_point_score (V e.val.1),normal_point_score (V f.val.1),normal_point_score (V g.val.1)]
    exact S
  have H₂ := limit_add _ _ _ _ (limit_add _ _ _ _ (l e) (l f)) (l g)
  intro ε hε
  obtain ⟨N,J⟩ := H₂ ε hε
  refine ⟨N,fun n hn=>?_⟩
  have Tn := J n hn
  dsimp [Z] at Tn
  change -ε≤(T n*T n)*(dot (C n e.val.1) (C n e.val.2)+dot (C n f.val.1) (C n f.val.2)+
    dot (C n g.val.1) (C n g.val.2))
  grind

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
