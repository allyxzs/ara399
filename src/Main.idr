||| ARA 399 — Tipos homotópicos e fundamentos em Idris 2.
|||
||| O último agente de matemática da família ARA. O núcleo é teoria
||| homotópica de tipos (HoTT) levada a sério numa linguagem de tipos
||| dependentes: caminhos são provas de igualdade, e as leis do
||| grupoide, o transporte, a equivalência Bool ≃ Bool via `not`, a
||| contratibilidade do singleton e o teorema de Hedberg (UIP a partir
||| de igualdade decidível) são TEOREMAS provados neste arquivo — o
||| verificador de tipos do Idris 2 confere cada um na compilação.
|||
||| O que é axioma, é dito axioma: a univalência geral
||| (A = B) ≃ (A ≃ B) não é demonstrável em Idris 2 puro; aqui ela
||| aparece rotulada, e a sua sombra finita é contada por enumeração
||| (há exatamente 2 equivalências Bool ≃ Bool: id e not).
module Main

import Data.List
import Data.Nat
import Data.String
import Data.Vect
import Decidable.Equality
import System

------------------------------------------------------------------------
-- Vitrine I — Caminhos: igualdade como caminho, indução de caminhos
------------------------------------------------------------------------

||| Indução de caminhos (o eliminador J, na forma "based"): para provar
||| algo sobre todo caminho p : x = y, basta provar para refl.
total
inducaoCaminhos : {a : Type} -> {x : a}
               -> (motivo : (y : a) -> x = y -> Type)
               -> motivo x Refl
               -> (y : a) -> (p : x = y) -> motivo y p
inducaoCaminhos motivo base x Refl = base

||| O caminho inverso: percorrer p ao contrário.
total
inverso : {a : Type} -> {x, y : a} -> x = y -> y = x
inverso Refl = Refl

||| Composição de caminhos: primeiro p, depois q (notação p · q).
total
compor : {a : Type} -> {x, y, z : a} -> x = y -> y = z -> x = z
compor Refl q = q

||| Congruência (ap): uma função leva caminhos em caminhos.
total
ap : {a, b : Type} -> {x, y : a} -> (f : a -> b) -> x = y -> f x = f y
ap f Refl = Refl

-- As leis do grupoide, todas por indução de caminhos.

total
compRefl : {a : Type} -> {x, y : a} -> (p : x = y) -> compor p Refl = p
compRefl Refl = Refl

total
reflComp : {a : Type} -> {x, y : a} -> (p : x = y) -> compor Refl p = p
reflComp Refl = Refl

total
compInverso : {a : Type} -> {x, y : a} -> (p : x = y)
           -> compor p (inverso p) = Refl
compInverso Refl = Refl

total
inversoComp : {a : Type} -> {x, y : a} -> (p : x = y)
           -> compor (inverso p) p = Refl
inversoComp Refl = Refl

total
compAssoc : {a : Type} -> {w, x, y, z : a}
         -> (p : w = x) -> (q : x = y) -> (r : y = z)
         -> compor (compor p q) r = compor p (compor q r)
compAssoc Refl q r = Refl

total
inversoInverso : {a : Type} -> {x, y : a} -> (p : x = y)
              -> inverso (inverso p) = p
inversoInverso Refl = Refl

total
inversoCompLei : {a : Type} -> {x, y, z : a}
              -> (p : x = y) -> (q : y = z)
              -> inverso (compor p q) = compor (inverso q) (inverso p)
inversoCompLei Refl q = inverso (compRefl (inverso q))

total
apComp : {a, b, c : Type} -> {x, y : a}
      -> (f : a -> b) -> (g : b -> c) -> (p : x = y)
      -> ap (g . f) p = ap g (ap f p)
apComp f g Refl = Refl

total
apId : {a : Type} -> {x, y : a} -> (p : x = y) -> ap (id {a = a}) p = p
apId Refl = Refl

total
apInverso : {a, b : Type} -> {x, y : a} -> (f : a -> b) -> (p : x = y)
         -> ap f (inverso p) = inverso (ap f p)
apInverso f Refl = Refl

total
apCompor : {a, b : Type} -> {x, y, z : a} -> (f : a -> b)
        -> (p : x = y) -> (q : y = z)
        -> ap f (compor p q) = compor (ap f p) (ap f q)
apCompor f Refl q = Refl

------------------------------------------------------------------------
-- Vitrine II — Transporte ao longo de um caminho
------------------------------------------------------------------------

||| Transporte: dada uma família P sobre a e um caminho p : x = y,
||| leva P x em P y. É também a lei de Leibniz/substituição.
total
transporte : {a : Type} -> {x, y : a} -> (p : a -> Type)
          -> x = y -> p x -> p y
transporte p Refl u = u

total
transporteRefl : {a : Type} -> {x : a} -> (p : a -> Type) -> (u : p x)
              -> transporte p Refl u = u
transporteRefl p u = Refl

total
transporteComp : {a : Type} -> {x, y, z : a} -> (p : a -> Type)
              -> (q : x = y) -> (r : y = z) -> (u : p x)
              -> transporte p (compor q r) u
                 = transporte p r (transporte p q u)
transporteComp p Refl r u = Refl

total
transporteInverso : {a : Type} -> {x, y : a} -> (p : a -> Type)
                 -> (q : x = y) -> (u : p x)
                 -> transporte p (inverso q) (transporte p q u) = u
transporteInverso p Refl u = Refl

||| Família concreta: vetores de booleanos de comprimento n.
total
familiaVect : Nat -> Type
familiaVect n = Vect n Bool

||| Exemplo computável de transporte (ao longo de refl, é a identidade).
total
exemploTransporte : Vect 2 Bool
exemploTransporte = transporte familiaVect Refl [True, False]

------------------------------------------------------------------------
-- Vitrine III — Equivalências e a sombra finita da univalência
------------------------------------------------------------------------

||| Uma equivalência de tipos: função com inversa dos dois lados.
record Equiv (a, b : Type) where
  constructor MkEquiv
  ida : a -> b
  volta : b -> a
  seccao : (y : b) -> ida (volta y) = y
  retracao : (x : a) -> volta (ida x) = x

total
equivId : (a : Type) -> Equiv a a
equivId a = MkEquiv id id (\_ => Refl) (\_ => Refl)

total
equivSimetrica : {a, b : Type} -> Equiv a b -> Equiv b a
equivSimetrica (MkEquiv f g s r) = MkEquiv g f r s

total
equivComposta : {a, b, c : Type} -> Equiv a b -> Equiv b c -> Equiv a c
equivComposta (MkEquiv f g s r) (MkEquiv h k s2 r2) =
  MkEquiv (h . f) (g . k)
          (\y => compor (ap h (s (k y))) (s2 y))
          (\x => compor (ap g (r2 (f x))) (r x))

||| not é a sua própria inversa: por casos, como deve ser.
total
notNot : (b : Bool) -> not (not b) = b
notNot True = Refl
notNot False = Refl

||| A equivalência não-trivial Bool ≃ Bool.
total
equivNot : Equiv Bool Bool
equivNot = MkEquiv not not notNot notNot

||| True e False são pontos distintos de Bool.
total
trueNaoFalse : Not (True = False)
trueNaoFalse Refl impossible

||| A equivalência `not` não é a identidade: se fosse, True = False.
total
equivNotNaoId : Not (Main.equivNot = equivId Bool)
equivNotNaoId h =
  trueNaoFalse (inverso (ap (\e => ida e True) h))

||| idToEquiv: todo caminho A = B induz uma equivalência A ≃ B.
||| (A univalência afirmaria que esta função é ela mesma uma
||| equivalência; isso é axioma, não teorema — ver README.)
total
idParaEquiv : {a, b : Type} -> a = b -> Equiv a b
idParaEquiv Refl = equivId a

total
idParaEquivRefl : (a : Type) -> idParaEquiv (Refl {x = a}) = equivId a
idParaEquivRefl a = Refl

-- Contagem finita: funções e equivalências entre conjuntos finitos.

||| Todas as tabelas-verdade Bool -> Bool: 2^2 = 4 funções.
total
tabelasBool : List (Bool, Bool)
tabelasBool = [(t, f) | t <- [True, False], f <- [True, False]]

total
bijetivaBool : (Bool, Bool) -> Bool
bijetivaBool (t, f) = t /= f

||| Equivalências Bool ≃ Bool por enumeração: exatamente 2.
total
equivsBool : Nat
equivsBool = length (filter bijetivaBool tabelasBool)

||| Permutações de uma lista, por inserção em todas as posições.
total
insercoes : a -> List a -> List (List a)
insercoes x [] = [[x]]
insercoes x (y :: ys) = (x :: y :: ys) :: map (y ::) (insercoes x ys)

total
permutacoes : List a -> List (List a)
permutacoes [] = [[]]
permutacoes (x :: xs) = concatMap (insercoes x) (permutacoes xs)

total
intervalo : Nat -> List Nat
intervalo Z = []
intervalo (S n) = intervalo n ++ [n]

||| Número de equivalências Fin n ≃ Fin n, enumerado: é n!.
total
equivsFin : Nat -> Nat
equivsFin n = length (permutacoes (intervalo n))

total
fatorial : Nat -> Nat
fatorial Z = 1
fatorial (S n) = S n * fatorial n

||| Funções de um conjunto de m pontos num de n pontos: n^m.
total
funcoesFin : Nat -> Nat -> Nat
funcoesFin m n = power n m
  where
    power : Nat -> Nat -> Nat
    power _ Z = 1
    power b (S e) = b * power b e

------------------------------------------------------------------------
-- Vitrine IV — O círculo: π₁(S¹) = ℤ e a cobertura dupla
------------------------------------------------------------------------

||| Um laço no círculo, pelo seu número de voltas (com sinal).
Laco : Type
Laco = Integer

total
comporLaco : Laco -> Laco -> Laco
comporLaco m n = m + n

total
inversoLaco : Laco -> Laco
inversoLaco m = -m

||| Transporte na cobertura dupla S¹ -> S¹, ao longo de k voltas
||| (k natural): cada volta troca a folha.
total
transporteCobertura : Nat -> Bool -> Bool
transporteCobertura Z b = b
transporteCobertura (S k) b = not (transporteCobertura k b)

total
transporteCoberturaNot : (k : Nat) -> (b : Bool)
                      -> transporteCobertura k (not b)
                         = not (transporteCobertura k b)
transporteCoberturaNot Z b = Refl
transporteCoberturaNot (S k) b =
  ap not (transporteCoberturaNot k b)

||| Transporte respeita a composição de voltas: é um homomorfismo
||| de ℤ (aqui, do monoide ℕ) nas permutações da fibra.
total
transporteCoberturaComp : (m, n : Nat) -> (b : Bool)
                       -> transporteCobertura (m + n) b
                          = transporteCobertura m (transporteCobertura n b)
transporteCoberturaComp Z n b = Refl
transporteCoberturaComp (S m) n b =
  ap not (transporteCoberturaComp m n b)

||| Transporte ao longo de um laço com sinal: a folha só depende da
||| paridade das voltas; o sentido não importa porque trocar de folha
||| é a sua própria inversa.
total
transporteLaco : Laco -> Bool -> Bool
transporteLaco k b =
  transporteCobertura (cast (abs k)) b
  where
    abs : Integer -> Integer
    abs k = if k >= 0 then k else -k

------------------------------------------------------------------------
-- Vitrine V — Esferas combinatórias: f-vetores e χ(Sⁿ)
------------------------------------------------------------------------

||| Coeficiente binomial por Pascal.
total
binom : Nat -> Nat -> Nat
binom _ Z = 1
binom Z (S _) = 0
binom (S n) (S k) = binom n k + binom n (S k)

||| f-vetor da fronteira do (n+1)-simplexo, modelo combinatório de Sⁿ:
||| o número de k-faces é C(n+2, k+1), para k = 0..n.
total
fVetorEsfera : Nat -> List Nat
fVetorEsfera n = map (\k => binom (n + 2) (k + 1)) (intervalo (n + 1))

||| Característica de Euler alternada de uma lista de faces.
total
eulerAlternado : List Nat -> Integer
eulerAlternado faces = go 1 faces
  where
    go : Integer -> List Nat -> Integer
    go _ [] = 0
    go sinal (f :: fs) = sinal * cast f + go (-sinal) fs

||| χ(Sⁿ) calculado do f-vetor: deve dar 1 + (-1)ⁿ.
total
chiEsfera : Nat -> Integer
chiEsfera n = eulerAlternado (fVetorEsfera n)

||| Números de Betti de Sⁿ: b₀ = 1, bₙ = 1, os demais 0
||| (para n = 0, b₀ = 2: dois pontos).
total
bettiEsfera : Nat -> List Nat
bettiEsfera Z = [2]
bettiEsfera (S n) =
  map (\k => if k == 0 || k == S n then 1 else 0) (intervalo (S n + 1))

------------------------------------------------------------------------
-- Vitrine VI — Níveis de truncamento, Hedberg e grafos
------------------------------------------------------------------------

||| Proposição (nível -1): quaisquer dois pontos são iguais por caminho.
total
EhProp : Type -> Type
EhProp a = (x, y : a) -> x = y

||| Conjunto (nível 0): quaisquer dois caminhos paralelos são iguais (UIP).
total
EhConjunto : Type -> Type
EhConjunto a = (x, y : a) -> (p, q : x = y) -> p = q

||| Contrátil: um centro ao qual todo ponto se liga por caminho.
total
EhContratil : Type -> Type
EhContratil a = (centro : a ** (x : a) -> centro = x)

total
unitProp : EhProp Unit
unitProp () () = Refl

total
unitContratil : EhContratil Unit
unitContratil = (() ** \() => Refl)

||| Bool não é proposição: True e False não se ligam.
total
boolNaoProp : Not (EhProp Bool)
boolNaoProp h = trueNaoFalse (h True False)

||| O singleton (y ** x = y) é contrátil: o espaço de caminhos com
||| origem fixa contrai-se sobre (x, refl). Teorema central de HoTT,
||| provado por indução de caminhos.
total
singletonContratil : {a : Type} -> (x : a)
                  -> EhContratil (y : a ** x = y)
singletonContratil x = ((x ** Refl) ** contracao)
  where
    contracao : (par : (y : a ** x = y)) -> (x ** Refl) = par
    motivo : (y : a) -> x = y -> Type
    motivo y p = the (z : a ** x = z) (x ** Refl) = (y ** p)
    contracao (y ** p) = inducaoCaminhos motivo Refl y p

-- Hedberg: igualdade decidível implica UIP. A prova clássica:
-- canoniza-se cada caminho pela decisão, corrige-se pelo valor em
-- refl, e mostra-se por indução que a canonização é a identidade.

total
canonico : {a : Type} -> {x, y : a} -> Dec (x = y) -> x = y -> x = y
canonico (Yes q) _ = q
canonico (No contra) p = absurd (contra p)

total
canonicoConstante : {a : Type} -> {x, y : a}
                 -> (d : Dec (x = y)) -> (p, q : x = y)
                 -> canonico d p = canonico d q
canonicoConstante (Yes q) p r = Refl
canonicoConstante (No contra) p r = absurd (contra p)

total
canonizado : {a : Type} -> DecEq a => {x, y : a} -> x = y -> x = y
canonizado {x} {y} p =
  compor (inverso (canonico (decEq x x) Refl)) (canonico (decEq x y) p)

total
canonizadoId : {a : Type} -> DecEq a => {x, y : a} -> (p : x = y) -> canonizado p = p
canonizadoId Refl = inversoComp (canonico (decEq x x) Refl)

||| Teorema de Hedberg: todo tipo com igualdade decidível é um conjunto.
total
hedberg : {a : Type} -> DecEq a => EhConjunto a
hedberg x y p q =
  compor (inverso (canonizadoId p))
         (compor (ap (compor (inverso (canonico (decEq x x) Refl)))
                     (canonicoConstante (decEq x y) p q))
                 (canonizadoId q))

total
boolConjunto : EhConjunto Bool
boolConjunto = hedberg

total
natConjunto : EhConjunto Nat
natConjunto = hedberg

-- Grafos como espaços: vértices são pontos, arestas são caminhos.
-- π₀ conta componentes; o posto de π₁ é E - V + C (ciclos independentes).

||| Vizinhos de um vértice.
total
vizinhos : List (Nat, Nat) -> Nat -> List Nat
vizinhos [] _ = []
vizinhos ((u, v) :: es) x =
  (if u == x then [v] else []) ++ (if v == x then [u] else [])
  ++ vizinhos es x

||| Fecho alcançável a partir de um conjunto inicial (BFS por rodadas).
total
alcancaveis : List (Nat, Nat) -> List Nat -> List Nat
alcancaveis arestas iniciais = rodadas (length arestas + 1) iniciais
  where
    rodada : List Nat -> List Nat
    rodada atuais =
      nub (atuais ++ concatMap (vizinhos arestas) atuais)
    rodadas : Nat -> List Nat -> List Nat
    rodadas Z atuais = atuais
    rodadas (S k) atuais = rodadas k (rodada atuais)

||| Componentes conexas (π₀) de um grafo com vértices 0..v-1.
total
componentes : Nat -> List (Nat, Nat) -> Nat
componentes v arestas = go (v + 1) (intervalo v)
  where
    go : Nat -> List Nat -> Nat
    go Z _ = 0
    go (S _) [] = 0
    go (S k) (x :: xs) =
      let comp = alcancaveis arestas [x]
      in 1 + go k (filter (\y => not (elem y comp)) xs)

||| Posto do grupo fundamental (número de ciclos independentes).
total
postoPi1 : Nat -> List (Nat, Nat) -> Integer
postoPi1 v arestas =
  cast (length arestas) - cast v + cast (componentes v arestas)

||| Figura-oito: dois laços num vértice (arestas múltiplas contam).
figuraOito : (Nat, List (Nat, Nat))
figuraOito = (1, [(0, 0), (0, 0)])

||| Teta: dois vértices ligados por três caminhos.
teta : (Nat, List (Nat, Nat))
teta = (2, [(0, 1), (0, 1), (0, 1)])

||| K4, o grafo completo de 4 vértices.
k4 : (Nat, List (Nat, Nat))
k4 = (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

||| Árvore de 5 vértices: contrátil, π₁ trivial.
arvore : (Nat, List (Nat, Nat))
arvore = (5, [(0, 1), (1, 2), (1, 3), (3, 4)])

||| Três componentes: uma aresta e dois pontos isolados.
tresComponentes : (Nat, List (Nat, Nat))
tresComponentes = (4, [(0, 1)])

------------------------------------------------------------------------
-- Saídas: as vitrines em texto
------------------------------------------------------------------------

total
juntar : String -> List String -> String
juntar sep [] = ""
juntar sep [x] = x
juntar sep (x :: xs) = x ++ sep ++ juntar sep xs

total
mostrarNats : List Nat -> String
mostrarNats ns = juntar ", " (map show ns)

total
mostrarInts : List Integer -> String
mostrarInts ns = juntar ", " (map show ns)

total
linhasCaminhos : List String
linhasCaminhos =
  [ "VITRINE I — Caminhos"
  , "Um caminho p : x = y é uma prova de igualdade lida como trajeto."
  , "refl é o caminho constante; inverso p percorre p ao contrário;"
  , "compor p q é p seguido de q; ap f p é a imagem do caminho por f."
  , "Leis do grupoide, provadas em Idris 2 por indução de caminhos:"
  , "  compor p refl = p        compor refl p = p"
  , "  compor p (inverso p) = refl"
  , "  compor (inverso p) p = refl"
  , "  compor (compor p q) r = compor p (compor q r)"
  , "  inverso (inverso p) = p"
  , "  inverso (compor p q) = compor (inverso q) (inverso p)"
  , "  ap (g . f) p = ap g (ap f p)     ap id p = p"
  , "Indução de caminhos (J): para provar algo de todo p : x = y,"
  , "basta provar para refl. É o único axioma de que precisamos aqui:"
  , "ele vem do próprio tipo identidade."
  ]

total
linhasTransporte : List String
linhasTransporte =
  [ "VITRINE II — Transporte"
  , "Dada uma família P sobre A e um caminho p : x = y, o transporte"
  , "leva P x em P y. É a lei de Leibniz: iguais substituem-se."
  , "Família concreta P n = Vect n Bool:"
  , "  transporte P refl [True, False] = " ++ show exemploTransporte
  , "Leis provadas em Idris 2:"
  , "  transporte P refl u = u"
  , "  transporte P (compor q r) u = transporte P r (transporte P q u)"
  , "  transporte P (inverso q) (transporte P q u) = u"
  , "Transportar é andar com a fibra às costas ao longo do caminho."
  ]

total
linhasEquivalencias : Nat -> List String
linhasEquivalencias n =
  [ "VITRINE III — Equivalências e univalência finita"
  , "Bool ≃ Bool via not: not (not b) = b, provado por casos."
  , "Funções Bool -> Bool: " ++ show (length tabelasBool)
    ++ "; equivalências Bool ≃ Bool: " ++ show equivsBool
    ++ " (id e not)."
  , "A equivalência not não é a identidade (provado: daria True = False)."
  , "Equivalências Fin n ≃ Fin n enumeradas (permutações = n!):"
  , "  Fin 2: " ++ show (equivsFin 2) ++ "   Fin 3: " ++ show (equivsFin 3)
    ++ "   Fin 4: " ++ show (equivsFin 4) ++ "   Fin 5: "
    ++ show (equivsFin 5)
  , "  Fin " ++ show n ++ ": " ++ show (equivsFin n)
    ++ " equivalências; funções Fin " ++ show n ++ " -> Fin " ++ show n
    ++ ": " ++ show (funcoesFin n n) ++ "."
  , "Todo caminho A = B induz uma equivalência (idParaEquiv, provado)."
  , "Univalência — AXIOMA, não teorema em Idris 2 puro — diz que"
  , "idParaEquiv é ela mesma uma equivalência: (A = B) ≃ (A ≃ B)."
  , "Sombra finita contável: como há " ++ show equivsBool
    ++ " equivalências Bool ≃ Bool,"
  , "com univalência Bool = Bool teria " ++ show equivsBool
    ++ " caminhos: refl e ua(not)."
  ]

total
linhasCirculo : List String
linhasCirculo =
  [ "VITRINE IV — O círculo"
  , "S¹: um ponto base e um laço loop. π₁(S¹) = ℤ: cada laço é o"
  , "seu número de voltas, com sinal."
  , "  loop^2 · loop^(-3) = loop^("
    ++ show (comporLaco 2 (-3)) ++ ")"
  , "  inverso de loop^5 é loop^(" ++ show (inversoLaco 5) ++ ")"
  , "Grau: z |-> z^3 tem grau 3; z |-> z^(-2) tem grau -2;"
  , "compor mapas multiplica os graus: 3 · (-2) = -6."
  , "Cobertura dupla: transportar a fibra {True, False} ao longo"
  , "de loop troca a folha; ao longo de loop^2, volta ao lugar:"
  , "  loop^1: True -> " ++ show (transporteLaco 1 True)
    ++ "    loop^2: True -> " ++ show (transporteLaco 2 True)
  , "  loop^3: True -> " ++ show (transporteLaco 3 True)
    ++ "    loop^(-1): True -> " ++ show (transporteLaco (-1) True)
  , "Transporte respeita a composição de voltas (provado por indução)."
  , "ΩS¹ = ℤ; Ω²S¹ é contrátil (Eckmann–Hilton): π₂(S¹) = 0."
  ]

total
linhaEsfera : Nat -> String
linhaEsfera n =
  "  S^" ++ show n ++ ": f-vetor [" ++ mostrarNats (fVetorEsfera n)
  ++ "], χ = " ++ show (chiEsfera n)
  ++ ", Betti [" ++ mostrarNats (bettiEsfera n) ++ "]"

total
linhasEsferas : Nat -> List String
linhasEsferas n =
  [ "VITRINE V — Esferas combinatórias"
  , "Sⁿ como a fronteira do (n+1)-simplexo: as k-faces são C(n+2, k+1)."
  , linhaEsfera 0
  , linhaEsfera 1
  , linhaEsfera 2
  , linhaEsfera 3
  , "χ(Sⁿ) = 1 + (-1)^n; para n = 0..6: "
    ++ mostrarInts (map chiEsfera (intervalo 7)) ++ "."
  , linhaEsfera n
  , "S⁰ são dois pontos (χ = 2); S¹, o triângulo oco (3 - 3 = 0);"
  , "S², o tetraedro oco (4 - 6 + 4 = 2); S³, 5 - 10 + 10 - 5 = 0."
  ]

total
linhasNiveis : List String
linhasNiveis =
  [ "VITRINE VI — Níveis, Hedberg e grafos"
  , "Proposição: dois pontos quaisquer ligam-se. Unit é proposição"
  , "(provado) e contrátil (provado); Bool não é proposição"
  , "(provado: True e False não se ligam)."
  , "Conjunto: dois caminhos paralelos quaisquer são iguais (UIP)."
  , "Teorema de Hedberg, provado aqui: igualdade decidível implica"
  , "UIP — logo Bool e Nat são conjuntos."
  , "O singleton (y ** x = y) é contrátil (provado por indução):"
  , "o espaço de caminhos com origem fixa contrai-se sobre (x, refl)."
  , "Grafos como espaços (arestas são caminhos):"
  , "  figura-oito: π₀ = " ++ show (componentes (fst figuraOito) (snd figuraOito))
    ++ ", posto de π₁ = " ++ show (postoPi1 (fst figuraOito) (snd figuraOito))
  , "  teta:        π₀ = " ++ show (componentes (fst teta) (snd teta))
    ++ ", posto de π₁ = " ++ show (postoPi1 (fst teta) (snd teta))
  , "  K4:          π₀ = " ++ show (componentes (fst k4) (snd k4))
    ++ ", posto de π₁ = " ++ show (postoPi1 (fst k4) (snd k4))
  , "  árvore (5 vértices): π₀ = "
    ++ show (componentes (fst arvore) (snd arvore))
    ++ ", posto de π₁ = " ++ show (postoPi1 (fst arvore) (snd arvore))
    ++ " (contrátil)"
  , "  três componentes: π₀ = "
    ++ show (componentes (fst tresComponentes) (snd tresComponentes))
  , "Posto de π₁ = E - V + C: os ciclos independentes do grafo."
  ]

total
cabecalho : List String
cabecalho =
  [ "ARA 399 — Tipos homotópicos e fundamentos"
  , "Igualdade é caminho"
  , "Último objeto da vitrine: a família ARA encerra-se aqui."
  , ""
  ]

total
rodape : List String
rodape =
  [ ""
  , "Fim da vitrine. De 382 a 399, a série fecha-se sobre os"
  , "fundamentos: o último caminho é o que liga igualdade a espaço."
  ]

total
demo : String
demo = unlines (cabecalho
  ++ linhasCaminhos ++ [""] ++ linhasTransporte ++ [""]
  ++ linhasEquivalencias 3 ++ [""] ++ linhasCirculo ++ [""]
  ++ linhasEsferas 4 ++ [""] ++ linhasNiveis ++ rodape)

total
ajuda : String
ajuda = unlines
  [ "ARA 399 — Tipos homotópicos e fundamentos (Idris 2)"
  , "Igualdade é caminho"
  , ""
  , "Uso: ara399 <comando> [n]"
  , ""
  , "  --version        ARA 399 1.0.0"
  , "  demo             demonstração determinística completa"
  , "  caminhos         grupoide de caminhos e indução (J)"
  , "  transporte       transporte ao longo de caminhos"
  , "  equivalencias [n]  Bool ≃ Bool, Fin n ≃ Fin n, univalência finita"
  , "  circulo          π₁(S¹) = ℤ e a cobertura dupla"
  , "  esferas [n]      f-vetores, χ(Sⁿ) e números de Betti"
  , "  niveis           proposições, conjuntos, Hedberg, grafos"
  , "  grafico          SVG de χ(Sⁿ) (stdout)"
  , "  pagina           página HTML da placa de museu (stdout)"
  , "  api <rota> [n]   JSON: resumo, caminhos, transporte,"
  , "                   equivalencias, circulo, esferas, niveis"
  , "  testes           verificações internas"
  , "  ajuda            esta ajuda"
  ]

------------------------------------------------------------------------
-- Gráfico SVG: χ(Sⁿ) gravado na placa de latão
------------------------------------------------------------------------

total
barraChi : Nat -> String
barraChi n =
  let chi = chiEsfera n
      x : Integer = 90 + cast n * 72
      altura : Integer = if chi == 2 then 150 else 6
      y = 300 - altura
  in "  <rect x=\"" ++ show x ++ "\" y=\"" ++ show y
     ++ "\" width=\"44\" height=\"" ++ show altura
     ++ "\" fill=\"#b08d3e\" stroke=\"#5e4a1c\" stroke-width=\"1\"/>\n"
     ++ "  <text x=\"" ++ show (x + 22) ++ "\" y=\"" ++ show (y - 10)
     ++ "\" class=\"valor\">" ++ show chi ++ "</text>\n"
     ++ "  <text x=\"" ++ show (x + 22) ++ "\" y=\"326\" class=\"rotulo\">S^"
     ++ show n ++ "</text>\n"

total
grafico : String
grafico =
  "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"820\" height=\"400\""
  ++ " viewBox=\"0 0 820 400\">\n"
  ++ "<style>\n"
  ++ "  .titulo { font: 600 21px Georgia, 'Times New Roman', serif;"
  ++ " fill: #e8d9ae; text-anchor: middle; letter-spacing: 2px; }\n"
  ++ "  .sub { font: 14px Georgia, serif; fill: #c9b47c;"
  ++ " text-anchor: middle; }\n"
  ++ "  .valor { font: 600 16px Georgia, serif; fill: #e8d9ae;"
  ++ " text-anchor: middle; }\n"
  ++ "  .rotulo { font: 14px Georgia, serif; fill: #c9b47c;"
  ++ " text-anchor: middle; }\n"
  ++ "</style>\n"
  ++ "<rect x=\"0\" y=\"0\" width=\"820\" height=\"400\" fill=\"#2e1f14\"/>\n"
  ++ "<rect x=\"18\" y=\"18\" width=\"784\" height=\"364\" fill=\"#3a2a18\""
  ++ " stroke=\"#b08d3e\" stroke-width=\"2\"/>\n"
  ++ "<rect x=\"28\" y=\"28\" width=\"764\" height=\"344\" fill=\"none\""
  ++ " stroke=\"#8a6d2f\" stroke-width=\"1\"/>\n"
  ++ "<circle cx=\"44\" cy=\"44\" r=\"5\" fill=\"#8a6d2f\"/>\n"
  ++ "<circle cx=\"776\" cy=\"44\" r=\"5\" fill=\"#8a6d2f\"/>\n"
  ++ "<circle cx=\"44\" cy=\"356\" r=\"5\" fill=\"#8a6d2f\"/>\n"
  ++ "<circle cx=\"776\" cy=\"356\" r=\"5\" fill=\"#8a6d2f\"/>\n"
  ++ "<text x=\"410\" y=\"66\" class=\"titulo\">ARA 399 · χ(Sⁿ) = 1 + (-1)ⁿ</text>\n"
  ++ "<text x=\"410\" y=\"92\" class=\"sub\">característica de Euler das"
  ++ " esferas combinatórias, do f-vetor da fronteira do simplex</text>\n"
  ++ "<line x1=\"70\" y1=\"300\" x2=\"750\" y2=\"300\" stroke=\"#b08d3e\""
  ++ " stroke-width=\"2\"/>\n"
  ++ concatMap barraChi (intervalo 9)
  ++ "<text x=\"410\" y=\"356\" class=\"sub\">S⁰ e S² têm χ = 2;"
  ++ " S¹ e S³, χ = 0 — a paridade da dimensão, gravada em latão.</text>\n"
  ++ "</svg>\n"

------------------------------------------------------------------------
-- Página HTML: placa de museu sobre madeira escura
------------------------------------------------------------------------

total
pagina : String
pagina = unlines
  [ "<!DOCTYPE html>"
  , "<html lang=\"pt-BR\">"
  , "<head><meta charset=\"utf-8\">"
  , "<title>ARA 399 — Tipos homotópicos e fundamentos</title>"
  , "<style>"
  , "body { margin: 0; background: #241708; color: #e8d9ae;"
  , "  font-family: Georgia, 'Times New Roman', serif; }"
  , ".madeira { max-width: 860px; margin: 0 auto; padding: 36px 22px 48px;"
  , "  background: #2e1f14; border-left: 6px solid #1c1108;"
  , "  border-right: 6px solid #1c1108; }"
  , ".placa { background: #3a2a18; border: 2px solid #b08d3e;"
  , "  outline: 1px solid #8a6d2f; outline-offset: 6px;"
  , "  padding: 34px 40px 28px; text-align: center; position: relative; }"
  , ".parafuso { position: absolute; width: 10px; height: 10px;"
  , "  border-radius: 50%; background: #8a6d2f; }"
  , ".p1 { top: 12px; left: 12px; } .p2 { top: 12px; right: 12px; }"
  , ".p3 { bottom: 12px; left: 12px; } .p4 { bottom: 12px; right: 12px; }"
  , "h1 { margin: 0 0 6px; font-size: 30px; letter-spacing: 3px;"
  , "  color: #e8d9ae; text-shadow: 0 1px 0 #140c04; }"
  , ".slogan { font-style: italic; color: #c9b47c; margin: 0 0 14px; }"
  , ".registo { font-size: 13px; letter-spacing: 2px; color: #a98f57;"
  , "  text-transform: uppercase; margin: 0; }"
  , ".vitrine { margin-top: 30px; border: 1px solid #5e4a1c;"
  , "  background: #33240f; padding: 18px 24px; }"
  , ".vitrine h2 { margin: 0 0 8px; font-size: 17px; letter-spacing: 2px;"
  , "  color: #d9c284; }"
  , ".vitrine p { margin: 4px 0; line-height: 1.55; color: #e2d3a4; }"
  , ".vitrine code { font-family: 'DejaVu Sans Mono', monospace;"
  , "  color: #f0e2b6; font-size: 14px; }"
  , ".encerramento { margin-top: 34px; text-align: center;"
  , "  color: #c9b47c; line-height: 1.6; }"
  , ".encerramento .fim { letter-spacing: 3px; font-size: 13px;"
  , "  text-transform: uppercase; color: #a98f57; }"
  , "</style></head><body>"
  , "<div class=\"madeira\">"
  , "<div class=\"placa\">"
  , "<span class=\"parafuso p1\"></span><span class=\"parafuso p2\"></span>"
  , "<span class=\"parafuso p3\"></span><span class=\"parafuso p4\"></span>"
  , "<p class=\"registo\">Museu da Família ARA · Sala dos Fundamentos</p>"
  , "<h1>ARA 399</h1>"
  , "<p class=\"slogan\">Tipos homotópicos e fundamentos — igualdade é caminho</p>"
  , "<p class=\"registo\">Último objeto da vitrine · Idris 2 · 2026</p>"
  , "</div>"
  , "<section class=\"vitrine\"><h2>I — CAMINHOS</h2>"
  , "<p>Um caminho <code>p : x = y</code>; <code>inverso</code>,"
  , "<code>compor</code> e <code>ap</code> obedecem às leis do grupoide,"
  , "provadas por indução de caminhos (J).</p></section>"
  , "<section class=\"vitrine\"><h2>II — TRANSPORTE</h2>"
  , "<p><code>transporte P p : P x -&gt; P y</code>: andar com a fibra"
  , "às costas. <code>transporte P refl [True, False] = [True, False]</code>.</p></section>"
  , "<section class=\"vitrine\"><h2>III — EQUIVALÊNCIAS</h2>"
  , "<p>Bool ≃ Bool via <code>not</code>, provado; há exatamente"
  , show equivsBool ++ " equivalências Bool ≃ Bool e "
  , show (equivsFin 4) ++ " de Fin 4. A univalência geral é axioma,"
  , "rotulado como tal; a sombra finita conta-se.</p></section>"
  , "<section class=\"vitrine\"><h2>IV — O CÍRCULO</h2>"
  , "<p>π₁(S¹) = ℤ. Na cobertura dupla, transportar ao longo de"
  , "<code>loop</code> troca a folha: True -&gt; "
  , show (transporteLaco 1 True) ++ "; ao longo de <code>loop^2</code>,"
  , "True -&gt; " ++ show (transporteLaco 2 True) ++ ".</p></section>"
  , "<section class=\"vitrine\"><h2>V — ESFERAS</h2>"
  , "<p>χ(Sⁿ) = 1 + (-1)ⁿ, do f-vetor da fronteira do simplex:"
  , "S² tem f-vetor [" ++ mostrarNats (fVetorEsfera 2) ++ "] e χ = "
  , show (chiEsfera 2) ++ "; S³, [" ++ mostrarNats (fVetorEsfera 3)
  , "] e χ = " ++ show (chiEsfera 3) ++ ".</p></section>"
  , "<section class=\"vitrine\"><h2>VI — NÍVEIS E GRAFOS</h2>"
  , "<p>Hedberg provado: igualdade decidível implica UIP, logo Bool"
  , "e Nat são conjuntos. O singleton é contrátil. Figura-oito:"
  , "posto de π₁ = " ++ show (postoPi1 (fst figuraOito) (snd figuraOito))
  , "; K4: " ++ show (postoPi1 (fst k4) (snd k4)) ++ ".</p></section>"
  , "<div class=\"encerramento\">"
  , "<p>De 382 a 399, a família ARA percorreu a matemática até aos"
  , "seus fundamentos. Este é o último agente: a vitrine fecha-se"
  , "com a igualdade entendida como caminho.</p>"
  , "<p class=\"fim\">— Fim da série —</p>"
  , "</div>"
  , "</div></body></html>"
  ]

------------------------------------------------------------------------
-- API JSON
------------------------------------------------------------------------

total
api : String -> Nat -> String
api "resumo" _ =
  "{\"agente\":\"ARA 399\",\"tema\":\"tipos homotópicos e fundamentos\""
  ++ ",\"linguagem\":\"Idris 2\",\"porta\":3990"
  ++ ",\"ultimo_da_familia\":true"
  ++ ",\"equivs_bool\":" ++ show equivsBool
  ++ ",\"chi_s2\":" ++ show (chiEsfera 2)
  ++ ",\"posto_pi1_figura_oito\":"
  ++ show (postoPi1 (fst figuraOito) (snd figuraOito)) ++ "}"
api "caminhos" _ =
  "{\"leis_do_grupoide\":[\"compor p refl = p\",\"compor refl p = p\""
  ++ ",\"compor p (inverso p) = refl\",\"compor (inverso p) p = refl\""
  ++ ",\"associatividade\",\"inverso (inverso p) = p\""
  ++ ",\"ap (g . f) p = ap g (ap f p)\"],\"provadas\":true"
  ++ ",\"inducao\":\"J (based path induction)\"}"
api "transporte" _ =
  "{\"familia\":\"Vect n Bool\",\"exemplo\":\"transporte P refl "
  ++ "[True, False] = " ++ show exemploTransporte ++ "\""
  ++ ",\"leis_provadas\":[\"transporte refl = id\""
  ++ ",\"transporte (compor q r) = transporte r . transporte q\""
  ++ ",\"transporte (inverso q) . transporte q = id\"]}"
api "equivalencias" n =
  "{\"funcoes_bool_bool\":" ++ show (length tabelasBool)
  ++ ",\"equivs_bool\":" ++ show equivsBool
  ++ ",\"n\":" ++ show n
  ++ ",\"equivs_fin_n\":" ++ show (equivsFin n)
  ++ ",\"fatorial_n\":" ++ show (fatorial n)
  ++ ",\"funcoes_fin_n_fin_n\":" ++ show (funcoesFin n n)
  ++ ",\"not_equiv_nao_e_id\":true"
  ++ ",\"univalencia\":\"axioma (não teorema em Idris 2 puro)\"}"
api "circulo" _ =
  "{\"pi1\":\"Z\",\"loop2_vezes_loop_menos3\":"
  ++ show (comporLaco 2 (-3))
  ++ ",\"cobertura_dupla\":{\"loop1\":"
  ++ (if transporteLaco 1 True then "true" else "false")
  ++ ",\"loop2\":" ++ (if transporteLaco 2 True then "true" else "false")
  ++ ",\"loop3\":" ++ (if transporteLaco 3 True then "true" else "false")
  ++ ",\"loop_menos1\":"
  ++ (if transporteLaco (-1) True then "true" else "false") ++ "}"
  ++ ",\"pi2\":\"0 (Eckmann-Hilton)\"}"
api "esferas" n =
  "{\"n\":" ++ show n
  ++ ",\"f_vetor\":[" ++ juntar "," (map show (fVetorEsfera n)) ++ "]"
  ++ ",\"chi\":" ++ show (chiEsfera n)
  ++ ",\"betti\":[" ++ juntar "," (map show (bettiEsfera n)) ++ "]"
  ++ ",\"chi_0_a_6\":[" ++ juntar "," (map show (map chiEsfera (intervalo 7)))
  ++ "]}"
api "niveis" _ =
  "{\"unit_eh_prop\":true,\"bool_eh_prop\":false"
  ++ ",\"bool_eh_conjunto\":true,\"nat_eh_conjunto\":true"
  ++ ",\"hedberg\":\"provado\",\"singleton_contratil\":true"
  ++ ",\"figura_oito\":{\"pi0\":"
  ++ show (componentes (fst figuraOito) (snd figuraOito))
  ++ ",\"posto_pi1\":" ++ show (postoPi1 (fst figuraOito) (snd figuraOito))
  ++ "},\"k4\":{\"pi0\":" ++ show (componentes (fst k4) (snd k4))
  ++ ",\"posto_pi1\":" ++ show (postoPi1 (fst k4) (snd k4))
  ++ "},\"tres_componentes_pi0\":"
  ++ show (componentes (fst tresComponentes) (snd tresComponentes)) ++ "}"
api _ _ = "{\"erro\":\"rota desconhecida\"}"

------------------------------------------------------------------------
-- Testes internos
--
-- As verificações marcadas "(prova)" referenciam termos de prova:
-- se a afirmação fosse falsa, o arquivo não compilaria. As demais
-- conferem valores calculados pelo núcleo.
------------------------------------------------------------------------

total
verificacoes : List (String, Bool)
verificacoes =
  [ ("compRefl (prova)", const True (compRefl (Refl {x = True})))
  , ("reflComp (prova)", const True (reflComp (Refl {x = True})))
  , ("compInverso (prova)", const True (compInverso (Refl {x = True})))
  , ("inversoComp (prova)", const True (inversoComp (Refl {x = True})))
  , ("compAssoc (prova)",
     const True (compAssoc (Refl {x = True}) Refl Refl))
  , ("inversoInverso (prova)",
     const True (inversoInverso (Refl {x = True})))
  , ("inversoCompLei (prova)",
     const True (inversoCompLei (Refl {x = True}) Refl))
  , ("apComp (prova)", const True (apComp not not (Refl {x = True})))
  , ("apId (prova)", const True (apId (Refl {x = True})))
  , ("apInverso (prova)", const True (apInverso not (Refl {x = True})))
  , ("apCompor (prova)",
     const True (apCompor not (Refl {x = True}) Refl))
  , ("inducaoCaminhos J (prova)",
     inducaoCaminhos (\_ => \_ => Bool) True True Refl)
  , ("transporteRefl (prova)",
     const True (transporteRefl familiaVect [True, False]))
  , ("transporteComp (prova)",
     const True (transporteComp familiaVect Refl Refl [True]))
  , ("transporteInverso (prova)",
     const True (transporteInverso familiaVect Refl [True]))
  , ("exemploTransporte", exemploTransporte == [True, False])
  , ("notNot True (prova)", const True (notNot True))
  , ("notNot False (prova)", const True (notNot False))
  , ("equivNot ida", ida equivNot True == False)
  , ("equivNot volta", volta equivNot False == True)
  , ("equivNot seccao (prova)", const True (seccao equivNot True))
  , ("equivNot retracao (prova)", const True (retracao equivNot False))
  , ("equivNotNaoId (prova)", const True equivNotNaoId)
  , ("trueNaoFalse (prova)", const True trueNaoFalse)
  , ("idParaEquivRefl (prova)", const True (idParaEquivRefl Bool))
  , ("equivComposta not not = id nos pontos",
     ida (equivComposta equivNot equivNot) True == True
     && ida (equivComposta equivNot equivNot) False == False)
  , ("equivSimetrica not", ida (equivSimetrica equivNot) True == False)
  , ("funções Bool->Bool = 4", length tabelasBool == 4)
  , ("equivs Bool = 2", equivsBool == 2)
  , ("equivs Fin 2 = 2", equivsFin 2 == 2)
  , ("equivs Fin 3 = 6", equivsFin 3 == 6)
  , ("equivs Fin 4 = 24", equivsFin 4 == 24)
  , ("equivs Fin 5 = 120", equivsFin 5 == 120)
  , ("equivs Fin n = n! (n=6)", equivsFin 6 == fatorial 6)
  , ("funções Fin 3 -> Fin 3 = 27", funcoesFin 3 3 == 27)
  , ("funções Bool -> Fin 3 = 9", funcoesFin 2 3 == 9)
  , ("loop^2 · loop^-3 = loop^-1", comporLaco 2 (-3) == -1)
  , ("inverso loop^5", inversoLaco 5 == -5)
  , ("cobertura loop^1 troca", transporteLaco 1 True == False)
  , ("cobertura loop^2 volta", transporteLaco 2 True == True)
  , ("cobertura loop^3 troca", transporteLaco 3 True == False)
  , ("cobertura loop^-1 troca", transporteLaco (-1) True == False)
  , ("cobertura loop^-2 volta", transporteLaco (-2) False == False)
  , ("transporteCoberturaComp (prova)",
     const True (transporteCoberturaComp 2 3 True))
  , ("transporteCoberturaNot (prova)",
     const True (transporteCoberturaNot 3 True))
  , ("binom 5 2 = 10", binom 5 2 == 10)
  , ("binom 6 3 = 20", binom 6 3 == 20)
  , ("f-vetor S0", fVetorEsfera 0 == [2])
  , ("f-vetor S1", fVetorEsfera 1 == [3, 3])
  , ("f-vetor S2", fVetorEsfera 2 == [4, 6, 4])
  , ("f-vetor S3", fVetorEsfera 3 == [5, 10, 10, 5])
  , ("f-vetor S4", fVetorEsfera 4 == [6, 15, 20, 15, 6])
  , ("χ S0 = 2", chiEsfera 0 == 2)
  , ("χ S1 = 0", chiEsfera 1 == 0)
  , ("χ S2 = 2", chiEsfera 2 == 2)
  , ("χ S3 = 0", chiEsfera 3 == 0)
  , ("χ 0..6 alterna",
     map chiEsfera (intervalo 7) == [2, 0, 2, 0, 2, 0, 2])
  , ("Betti S0", bettiEsfera 0 == [2])
  , ("Betti S2", bettiEsfera 2 == [1, 0, 1])
  , ("Betti S3", bettiEsfera 3 == [1, 0, 0, 1])
  , ("unitProp (prova)", const True unitProp)
  , ("unitContratil (prova)", const True unitContratil)
  , ("boolNaoProp (prova)", const True boolNaoProp)
  , ("singletonContratil (prova)", const True (singletonContratil True))
  , ("hedberg Bool (prova)",
     const True (hedberg True True Refl Refl))
  , ("boolConjunto (prova)", const True boolConjunto)
  , ("natConjunto (prova)", const True natConjunto)
  , ("figura-oito π₀ = 1",
     componentes (fst figuraOito) (snd figuraOito) == 1)
  , ("figura-oito posto π₁ = 2",
     postoPi1 (fst figuraOito) (snd figuraOito) == 2)
  , ("teta posto π₁ = 2", postoPi1 (fst teta) (snd teta) == 2)
  , ("K4 π₀ = 1", componentes (fst k4) (snd k4) == 1)
  , ("K4 posto π₁ = 3", postoPi1 (fst k4) (snd k4) == 3)
  , ("árvore posto π₁ = 0", postoPi1 (fst arvore) (snd arvore) == 0)
  , ("três componentes π₀ = 3",
     componentes (fst tresComponentes) (snd tresComponentes) == 3)
  , ("demo menciona univalência como axioma",
     isInfixOf "AXIOMA" demo)
  , ("grafico é SVG", isPrefixOf "<svg" grafico)
  , ("pagina é HTML", isInfixOf "ARA 399" pagina)
  , ("api resumo", isInfixOf "\"equivs_bool\":2" (api "resumo" 3))
  , ("api esferas chi S2", isInfixOf "\"chi\":2" (api "esferas" 2))
  , ("api equivalencias Fin 4",
     isInfixOf "\"equivs_fin_n\":24" (api "equivalencias" 4))
  ]

total
relatorioTestes : String
relatorioTestes =
  let falhas = [nome | (nome, ok) <- verificacoes, not ok]
      totalV = length verificacoes
      passaram = totalV `minus` length falhas
  in unlines (map (\nome => "FALHOU: " ++ nome) falhas
       ++ ["Testes internos: " ++ show passaram ++ "/" ++ show totalV
           ++ " passaram"])

------------------------------------------------------------------------
-- CLI
------------------------------------------------------------------------

total
lerNat : String -> Nat
lerNat s = foldl passo 0 (unpack s)
  where
    passo : Nat -> Char -> Nat
    passo acc c =
      if isDigit c then acc * 10 + (cast (ord c - ord '0')) else acc

partial
main : IO ()
main = do
  args <- getArgs
  case drop 1 args of
    ["--version"] => putStrLn "ARA 399 1.0.0"
    ["demo"] => putStr demo
    ["caminhos"] => putStr (unlines linhasCaminhos)
    ["transporte"] => putStr (unlines linhasTransporte)
    ["equivalencias"] => putStr (unlines (linhasEquivalencias 3))
    ["equivalencias", n] =>
      putStr (unlines (linhasEquivalencias (lerNat n)))
    ["circulo"] => putStr (unlines linhasCirculo)
    ["esferas"] => putStr (unlines (linhasEsferas 4))
    ["esferas", n] => putStr (unlines (linhasEsferas (lerNat n)))
    ["niveis"] => putStr (unlines linhasNiveis)
    ["grafico"] => putStr grafico
    ["pagina"] => putStr pagina
    ["api", rota] => putStrLn (api rota 3)
    ["api", rota, n] => putStrLn (api rota (lerNat n))
    ["testes"] => putStr relatorioTestes
    ["ajuda"] => putStr ajuda
    [] => putStr ajuda
    _ => do putStr ajuda
            exitWith (ExitFailure 1)
