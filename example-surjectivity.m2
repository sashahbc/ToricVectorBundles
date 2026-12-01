needsPackage "ToricVectorBundles2"

---- CODE ----

genericFibre := E -> (
	X = variety E;
        minE = min apply(filtrationJumps E, min );
	return filteredPiece(E,(rays X)#0,minE)
)

isSurjective2 := f -> (
    E := source f;
    F := target f;
    X := variety E;
    (Ej, Fj) := (filtrationJumps E, filtrationJumps F);
    -- One needs to check over all cones in the fan...
    -- This is because we can fail to be surjective on a codim k locus.
    for sigma in max X do (
        -- the only indices we need to check are those where the filtration changes.
        inds := unique flatten for i in sigma list Ej_i | Fj_i;
        -- for each cone, we intersect the filtrations, and check surjectivity on this intersection.
        for i in inds list (
            Ei := intersect(apply(sigma, r -> image filteredPiece(E,(rays X)#r,i)));
            Fi := intersect(apply(sigma, r -> image filteredPiece(F,(rays X)#r,i)));
            if image(matrix f * gens Ei) != Fi then return false
            )
        );
    true
    )

---- EXAMPLE 1 ----

A2 = affineSpace 2

E = lineBundle(-A2_0) ++ lineBundle(-A2_1)
-- filtrations E

OA2 = trivialBundle(A2,1)

p = map(OA2,E, matrix {{1,1}})
assert( isWellDefined p )

---- "reflexive cokernel":
assert( rank cokernel p  == 0 )

---- WRONG, the true cokernel is the skyscraper sheaf at 0:
-- isSurjective p 

assert( not isSurjective2 p )

---- EXAMPLE 2 ----
		
X = toricProjectiveSpace 3

L = lineBundle(-X_0)
OX = trivialBundle(X,1)

f = map(OX,L, matrix{{1}})
assert( isWellDefined f )

assert( rank cokernel f == 0 )

-- isSurjective f

assert( not isSurjective2 f )

---- EXAMPLE 3 ----
		
X = toricProjectiveSpace 3
TX = tangentBundle X; 
OX = trivialBundle(X,1);
Ls = lineBundle X_0 ++ lineBundle X_1 ++ lineBundle X_2 ++ lineBundle X_3;

f = map(Ls,OX,matrix(QQ,{{1},{1},{1},{1}}));
g = map(TX,Ls, transpose sub(matrix rays X,QQ));

assert( isWellDefined f )
assert( isWellDefined g )

assert( not isSurjective2 f )
assert( isSurjective2 g )


