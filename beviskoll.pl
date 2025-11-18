%valid_rule(CurLine, PrevLines).

in_list(X, [X|_]).
in_list(X, [_|T]) :-
    in_list(X, T).

is_premise([_, A, premise], Premises) :-
    in_list(A, Premises).

is_assumption([_, _, assumption]).

is_goal([_, A, _], Goal) :-
    A == Goal.

valid_rule([_, A, copy(X)], PrevLines, CurBoxDepth, _) :- % copy x
    nth1(X, PrevLines, [_, A, _, DepthX, _]),
    DepthX =< CurBoxDepth.

valid_rule([_, and(A,B), andint(X,Y)], PrevLines, _, _) :- % ∧i x,y
    nth1(X, PrevLines, [_, A, _, _, _]),
    nth1(Y, PrevLines, [_, B, _, _, _]).

valid_rule([_, A, andel1(X)], PrevLines, _, _) :- % ∧e1 x
    nth1(X, PrevLines, [_, and(A,_), _, _, _]).

valid_rule([_,  B, andel2(X)], PrevLines, _, _) :- % ∧e2 x
    nth1(X, PrevLines, [_, and(_,B), _, _, _]).

valid_rule([_, or(A,B), orint1(X)], PrevLines, _, _) :- % ∨i1 x
    nth1(X, PrevLines, [_, A, _, _, _]).

valid_rule([_, or(A,B), orint2(X)], PrevLines, _, _) :- % ∨i2 x
    nth1(X, PrevLines, [_, B, _, _, _]).

valid_rule([_, C, orel(X,Y,U,V,W)], PrevLines, _, _) :- % ∨e x,y–u,v–w
    nth1(X, PrevLines, [_, or(A,B), _, _, _]),
    nth1(Y, PrevLines, [_, A, assumption, Depth1, BoxId1]),
    nth1(V, PrevLines, [_, B, assumption, Depth2, BoxId2]),
    nth1(U, PrevLines, [_, C, _, Depth1, BoxId1]),
    nth1(W, PrevLines, [_, C, _, Depth2, BoxId2]).

valid_rule([_, imp(A,B), impint(X,Y)], PrevLines, _, _) :- % →i x–y
    nth1(X, PrevLines, [_, A, assumption, Depth, BoxId]),
    nth1(Y, PrevLines, [_, B, _, Depth, BoxId]).

valid_rule([_, B, impel(X,Y)], PrevLines, _, _) :- % →e x,y
    nth1(X, PrevLines, [_, A, _, _, _]),
    nth1(Y, PrevLines, [_, imp(A,B), _, _, _]).

valid_rule([_, neg(A), negint(X,Y)], PrevLines, _, _) :- % ¬i x-y
    nth1(X, PrevLines, [_, A, assumption, Depth, BoxId]),
    nth1(Y, PrevLines, [_, cont, _, Depth, BoxId]).

valid_rule([_, cont, negel(X,Y)], PrevLines, _, _) :- % ¬e x
    nth1(X, PrevLines, [_, A, _, _, _]),
    nth1(Y, PrevLines, [_, neg(A), _, _, _]).

valid_rule([_, A, contel(X)], PrevLines, _, _) :- % ⊥e x
    nth1(X, PrevLines, [_, cont, _, _, _]).

valid_rule([_, neg(neg(A)), negnegint(X)], PrevLines, CurBoxDepth, CurBoxId) :- % ¬¬i x
    nth1(X, PrevLines, [_, A, _, DepthX, BoxId]),
    DepthX =< CurBoxDepth,
    BoxId == CurBoxId.

valid_rule([_, A, negnegel(X)], PrevLines, CurBoxDepth, _) :- % ¬¬e x
    nth1(X, PrevLines, [_, neg(neg(A)), _, Depth, _]),
    Depth =< CurBoxDepth.

valid_rule([_, neg(A), mt(X,Y)], PrevLines, _, _) :- % MT x,y
    nth1(X, PrevLines, [_, imp(A,B), _, _, _]),
    nth1(Y, PrevLines, [_, neg(B), _, _, _]).

valid_rule([_, A, pbc(X,Y)], PrevLines, _, _) :- % PBC x-y
    nth1(X, PrevLines, [_, neg(A), assumption, Depth, BoxId]),
    nth1(Y, PrevLines, [_, cont, _, Depth, BoxId]).

valid_rule([_, or(A, neg(A)), lem], PrevLines, _, _). % LEM

%valid_proof(Prems, Goal, Proof, Previous)

is_box(Line) :-
    is_list(Line),
    Line = [H|_],
    is_list(H),
    is_assumption(H).

fill_lines(StartNum, 0, [], _) :- !.

fill_lines(StartNum, Count, [[StartNum, dummy, dummy, BoxDepth, 0]|Rest], BoxDepth) :-
    Count > 0,
    Count2 is Count - 1,
    NextNum is StartNum + 1,
    fill_lines(NextNum, Count2, Rest, BoxDepth).

add_lines(StartNum, PrevLines, Count, NewPrevLines, BoxDepth) :-
    fill_lines(StartNum, Count, Lines, BoxDepth),
    append(PrevLines, Lines, NewPrevLines).

valid_proof(_,_,[],PrevLines, PrevLines, _, _).

valid_proof(Prems, G, [Line|Rest], PrevLines, FinalPrevLines, BoxDepth, MaxBoxId) :-
    (is_box(Line) ->
    Line = [Assumpt|BoxLines],
    Assumpt = [Num, Formula, Rule],
    BoxDepth2 is BoxDepth + 1,
    MaxBoxId2 is MaxBoxId + 1,
    AssumptBoxId = [Num, Formula, Rule, BoxDepth2, MaxBoxId2],
    append(PrevLines, [AssumptBoxId], BoxPrevLines),
    valid_box(Prems, G, BoxLines, BoxPrevLines, BoxEndLine, BoxDepth2, MaxBoxId2),
    [StartLineNum, _, _, _, _] = AssumptBoxId,
    [EndLineNum, Formula2, Rule2, Depth2, _] = BoxEndLine,
    NewBoxEndLine = [EndLineNum, Formula2, Rule2, Depth2, MaxBoxId2],
    CountBoxLines0 is EndLineNum - StartLineNum - 1,
    CountBoxLines is max(0, CountBoxLines0),
    add_lines(StartLineNum, BoxPrevLines, CountBoxLines, NewPrevLines, BoxDepth2),
    append(NewPrevLines, [NewBoxEndLine], NewPrev),
    NewMaxBoxId is MaxBoxId2
    ;
    Line = [Num, Formula, Rule],
    (is_premise(Line, Prems); valid_rule(Line, PrevLines, BoxDepth, MaxBoxId)) ->
    Line2 = [Num, Formula, Rule, BoxDepth, 0],
    append(PrevLines, [Line2], NewPrev),
    NewMaxBoxId is MaxBoxId
    ),
    valid_proof(Prems, G, Rest, NewPrev, FinalPrevLines, BoxDepth, NewMaxBoxId).

valid_box(_,_,[], PrevLines, LastLine, _, _) :-
    last(PrevLines, LastLine).

valid_box(Prems, G, [Line|Rest], PrevLines, LastLine, BoxDepth, MaxBoxId) :-
    valid_proof(Prems, G, [Line], PrevLines, UpdatedPrev, BoxDepth, MaxBoxId),
    valid_box(Prems, G, Rest, UpdatedPrev, LastLine, BoxDepth, MaxBoxId).
    


verify(InputFileName) :-
    see(InputFileName),
    read(Prems),
    read(Goal),
    read(Proof),
    seen,
    last(Proof, LastLine),
    (is_goal(LastLine, Goal)-> true; write("no"), nl, fail),
    (valid_proof(Prems, Goal, Proof, [], _FinalPrevLines, 0, 0) -> write("yes"), nl;
    write("no"), nl, fail), !.






