%valid_rule(CurLine, PrevLines).

in_list(X, [X|_]).
in_list(X, [_|T]) :-
    in_list(X, T).

is_premise([_, A, premise], Premises) :-
    in_list(A, Premises).

is_assumption([_, _, assumption]).

is_goal([_, A, _], Goal) :-
    A == Goal.

valid_rule([_, A, copy(X)], PrevLines) :- % copy x
    nth1(X, PrevLines, [_, A, _]).

valid_rule([_, and(A,B), andint(X,Y)], PrevLines) :- % ∧i x,y
    nth1(X, PrevLines, [_, A, _]),
    nth1(Y, PrevLines, [_, B, _]).

valid_rule([_, A, andel1(X)], PrevLines) :- % ∧e1 x
    nth1(X, PrevLines, [_, and(A,B), _]).

valid_rule([_,  B, andel2(X)], PrevLines) :- % ∧e2 x
    nth1(X, PrevLines, [_, and(A,B), _]).

valid_rule([_, or(A,B), orint1(X)], PrevLines) :- % ∨i1 x
    nth1(X, PrevLines, [_, A, _]).

valid_rule([_, or(A,B), orint2(X)], PrevLines) :- % ∨i2 x
    nth1(X, PrevLines, [_, B, _]).

valid_rule([_, C, orel(X,Y,U,V,W)], PrevLines) :- % ∨e x,y–u,v–w
    nth1(X, PrevLines, [_, or(A,B), _]),
    nth1(Y, PrevLines, [_, A, assumption]),
    nth1(V, PrevLines, [_, B, assumption]),
    nth1(U, PrevLines, [_, C, _]),
    nth1(W, PrevLines, [_, C, _]).

valid_rule([_, imp(A,B), impint(X,Y)], PrevLines) :- % →i x–y
    nth1(X, PrevLines, [_, A, assumption]),
    nth1(Y, PrevLines, [_, B, _]).

valid_rule([_, B, impel(X,Y)], PrevLines) :- % →e x,y
    nth1(X, PrevLines, [_, A, _]),
    nth1(Y, PrevLines, [_, imp(A,B), _]).

valid_rule([_, neg(A), negint(X,Y)], PrevLines) :- % ¬i x-y
    nth1(X, PrevLines, [_, A, assumption]),
    nth1(Y, PrevLines, [_, cont, _]).

valid_rule([_, cont, negel(X,Y)], PrevLines) :- % ¬e x
    nth1(X, PrevLines, [_, A, _]),
    nth1(Y, PrevLines, [_, neg(A), _]).

valid_rule([_, A, contel(X)], PrevLines) :- % ⊥e x
    nth1(X, PrevLines, [_, cont, _]).

valid_rule([_, neg(neg(A)), negnegint(X)], PrevLines) :- % ¬¬i x
    nth1(X, PrevLines, [_, A, _]).

valid_rule([_, A, negnegel(X)], PrevLines) :- % ¬¬e x
    nth1(X, PrevLines, [_, neg(neg(A)), _]).

valid_rule([_, neg(A), mt(X,Y)], PrevLines) :- % MT x,y
    nth1(X, PrevLines, [_, imp(A,B), _]),
    nth1(Y, PrevLines, [_, neg(B), _]).

valid_rule([_, A, pbc(X,Y)], PrevLines) :- % PBC x-y
    nth1(X, PrevLines, [_, neg(A), assumption]),
    nth1(Y, PrevLines, [_, cont, _]).

valid_rule([_, or(A, neg(A)), lem], PrevLines). % LEM

%valid_proof(Prems, Goal, Proof, Previous)

valid_proof(Prems, G, [[H|T]|N], PrevLines) :-
    (is_list(H) -> valid_box_start(Prems, G, [H|T], PrevLines, [X|L], [Y|M]),
    Rem = Y-X-1,
    append(PrevLines, [[X|L]], Z0),
    create_dummy_list(Z1, Rem, Z0),
    append(Z1, [[Y|M]], Z), valid_proof(Prems, G, N, Z);
    (
    is_premise([H|T], Prems)
    ;
    valid_rule([H|T], PrevLines)),
    append(PrevLines, [[H|T]], X),
    (is_goal([H|T], G) -> true ;
    valid_proof(Prems, G, N, X))).

valid_box_start(Prems, G, [[H|T]|N], PrevLines, Assumption, EndLine) :-
    is_assumption([H|T]),
    append(PrevLines, [[H|T]], X),
    Assumption = [H|T],
    valid_box(Prems, G, N, X, EndLine).


valid_box(Prems, G, [[H|T]|N], PrevLines, EndLine) :-
    (is_list(H) -> valid_box_start(Prems, G, [H|T], PrevLines, [X|L], [Y|M]),
    Rem = Y-X-1,
    append(PrevLines, [[X|L]], Z0),
    create_dummy_list(Z1, Rem, Z0),
    append(Z1, [[Y|M]], Z),
    valid_box(Prems, G, N, Z, EndLine)
    ;
    (
    is_premise([H|T], Prems)
    ;
    valid_rule([H|T], PrevLines)),
    append(PrevLines, [[H|T]], W),
    (length(N, 0) -> EndLine = [H|T] ; valid_box(Prems, G, N, W, EndLine))).


create_dummy_list(Dummy, N, X) :-
N =:= 0 -> Dummy = X ; N0 = N-1, append(X, [[]], Y), create_dummy_list(Dummy, N0, Y).





verify(InputFileName) :-
    see(InputFileName),
    read(Prems),
    read(Goal),
    read(Proof),
    seen,
    valid_proof(Prems, Goal, Proof, []).






