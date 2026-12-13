# ARA 399 — Tipos homotópicos e fundamentos em Idris 2

![logo](assets/logo.svg)

**Igualdade é caminho**

![demo](assets/demo.gif)

Uma placa de museu, latão gravado sobre madeira escura, e dentro da
vitrine o último objeto: os fundamentos da matemática lidos como
espaços. Na teoria homotópica de tipos (HoTT), uma prova de
igualdade `p : x = y` é um **caminho** de `x` a `y`; tipos são
espaços, equivalências são homotopias, e a univalência diz que
tipos equivalentes são iguais. Todo o núcleo é escrito em
**Idris 2**, linguagem de tipos dependentes — e aqui isso importa:
as leis do grupoide de caminhos, o transporte, a equivalência
`Bool ≃ Bool` via `not`, a contratibilidade do singleton e o
teorema de Hedberg não são apenas calculados, são **provados**, e o
verificador de tipos confere cada prova na compilação.

Este é o **último agente de matemática da família ARA**. A leva
382–399 fecha a série, e fecha sobre os fundamentos: depois de
percorrer a matemática área a área, a família termina na pergunta
que está por baixo de todas elas — o que é, afinal, ser igual?

![print](assets/print.png)

![gráfico](assets/grafico.svg)

## Perguntas e respostas

| Pergunta | Resposta |
|---|---|
| O que é um caminho `p : x = y`? | Uma prova de igualdade lida como trajeto; `refl`, `inverso`, `compor` e `ap` obedecem às leis do grupoide — **provadas** por indução de caminhos (J) |
| O que faz o transporte? | `transporte P p : P x → P y`: anda com a fibra às costas; `transporte P refl [True, False] = [True, False]` |
| Quantas equivalências `Bool ≃ Bool` há? | **2** — `id` e `not` (de 4 funções); `not` provadamente não é a identidade |
| E `Fin n ≃ Fin n`? | **n!**, enumerado: Fin 2 → 2, Fin 3 → 6, Fin 4 → **24**, Fin 5 → 120 |
| A univalência é provada aqui? | **Não — é axioma**, e está rotulada como tal. Provado é `idParaEquiv`; a sombra finita conta-se: com univalência, `Bool = Bool` teria 2 caminhos |
| Qual é π₁(S¹)? | **ℤ**: cada laço é o seu número de voltas; `loop² · loop⁻³ = loop⁻¹` |
| Transportar na cobertura dupla ao longo de `loop`? | Troca a folha: `True → False`; ao longo de `loop²`, `True → True` |
| χ(Sⁿ)? | **1 + (−1)ⁿ**: n = 0..6 → 2, 0, 2, 0, 2, 0, 2, do f-vetor da fronteira do simplex |
| f-vetor de S³? | **[5, 10, 10, 5]**, χ = 0; S²: [4, 6, 4], χ = 2 |
| Bool é proposição? E conjunto? | Não é proposição (`True ≠ False`, provado); é conjunto, pelo teorema de **Hedberg provado** aqui (igualdade decidível ⇒ UIP) |
| O singleton `(y ** x = y)`? | **Contrátil** — provado por indução de caminhos |
| Posto de π₁ da figura-oito? E de K4? | **2** e **3** (E − V + C); árvore tem posto 0 |

## Como rodar

Requer o Idris 2 (v0.8.0, bootstrap com Chez Scheme) — ou qualquer
Idris 2 recente no PATH. O lançador procura, nesta ordem:
`$IDRIS2_BIN`, `~/idris2-ara399/prefix/bin/idris2`,
`~/.idris2/bin/idris2`, `./idris2/bin/idris2` e `idris2` no PATH; o
Chez Scheme em `$SCHEME`, `~/chez-ara399/chez` ou `chez`/`chezscheme`
no PATH. Na primeira execução o lançador compila `src/Main.idr`
para `build/exec/` — é nessa hora que as provas são conferidas — e
nas seguintes executa o binário já compilado.

```sh
chmod +x bin/ara399
./bin/ara399 --version
./bin/ara399 demo
./bin/ara399 equivalencias 4
make test
make serve   # http://127.0.0.1:3990
```

Saída real de `./bin/ara399 circulo`:

```text
VITRINE IV — O círculo
S¹: um ponto base e um laço loop. π₁(S¹) = ℤ: cada laço é o
seu número de voltas, com sinal.
  loop^2 · loop^(-3) = loop^(-1)
  inverso de loop^5 é loop^(-5)
Grau: z |-> z^3 tem grau 3; z |-> z^(-2) tem grau -2;
compor mapas multiplica os graus: 3 · (-2) = -6.
Cobertura dupla: transportar a fibra {True, False} ao longo
de loop troca a folha; ao longo de loop^2, volta ao lugar:
  loop^1: True -> False    loop^2: True -> True
  loop^3: True -> False    loop^(-1): True -> False
Transporte respeita a composição de voltas (provado por indução).
ΩS¹ = ℤ; Ω²S¹ é contrátil (Eckmann–Hilton): π₂(S¹) = 0.
```

Saída real de `./bin/ara399 esferas 3`:

```text
VITRINE V — Esferas combinatórias
Sⁿ como a fronteira do (n+1)-simplexo: as k-faces são C(n+2, k+1).
  S^0: f-vetor [2], χ = 2, Betti [2]
  S^1: f-vetor [3, 3], χ = 0, Betti [1, 1]
  S^2: f-vetor [4, 6, 4], χ = 2, Betti [1, 0, 1]
  S^3: f-vetor [5, 10, 10, 5], χ = 0, Betti [1, 0, 0, 1]
χ(Sⁿ) = 1 + (-1)^n; para n = 0..6: 2, 0, 2, 0, 2, 0, 2.
  S^3: f-vetor [5, 10, 10, 5], χ = 0, Betti [1, 0, 0, 1]
S⁰ são dois pontos (χ = 2); S¹, o triângulo oco (3 - 3 = 0);
S², o tetraedro oco (4 - 6 + 4 = 2); S³, 5 - 10 + 10 - 5 = 0.
```

## Comandos

| Comando | O que faz |
|---|---|
| `--version` | `ARA 399 1.0.0` |
| `demo` | demonstração determinística completa (88 linhas, as seis vitrines) |
| `caminhos` | grupoide de caminhos e indução (J) |
| `transporte` | transporte ao longo de caminhos e as suas leis |
| `equivalencias [n]` | Bool ≃ Bool, Fin n ≃ Fin n, univalência finita |
| `circulo` | π₁(S¹) = ℤ, graus e a cobertura dupla |
| `esferas [n]` | f-vetores, χ(Sⁿ) e números de Betti |
| `niveis` | proposições, conjuntos, Hedberg, grafos |
| `grafico` | SVG de χ(Sⁿ) (stdout) |
| `pagina` | página HTML da placa de museu (stdout) |
| `api <rota> [n]` | JSON: `resumo`, `caminhos`, `transporte`, `equivalencias`, `circulo`, `esferas`, `niveis` |
| `testes` | 80 verificações internas em Idris 2 |
| `ajuda` | ajuda |

## Web e API

`make serve` sobe um despachante Python mínimo em **127.0.0.1:3990**
(o núcleo e as provas são todos Idris 2; o despachante só repassa
rotas, porque o Idris 2 de linha de comando não expõe um servidor
HTTP simples sem bibliotecas extras). A página é a placa de museu:
latão gravado sobre madeira escura, parafusos nos cantos, seis
vitrines e o registo de encerramento.

- `GET /` — página da placa
- `GET /api/resumo`, `/api/caminhos`, `/api/transporte`,
  `/api/circulo`, `/api/niveis` — JSON
- `GET /api/equivalencias?n=4`, `/api/esferas?n=3` — JSON com `n`
  de 0 a 8 (fora disso, 400)
- rota desconhecida: 404; método diferente de GET: 405

Exemplo real de `GET /api/esferas?n=3`:

```json
{"n":3,"f_vetor":[5,10,10,5],"chi":0,"betti":[1,0,0,1],"chi_0_a_6":[2,0,2,0,2,0,2]}
```

## A matemática, vitrine a vitrine

**Vitrine I — caminhos.** O tipo identidade `x = y` tem um único
construtor, `refl`, e um eliminador, a indução de caminhos (J):
para provar algo de todo `p : x = y`, basta provar para `refl`.
Dela saem `inverso`, `compor`, `ap` e todas as leis do grupoide —
unidade, inverso, associatividade, `ap (g ∘ f) = ap g ∘ ap f` —
cada uma um termo de prova conferido pelo Idris 2.

**Vitrine II — transporte.** Uma família `P` sobre `A` é um fibrado;
um caminho `p : x = y` transporta a fibra `P x` para `P y`. As leis
`transporte refl = id`, `transporte (p · q) = transporte q ∘
transporte p` e `transporte p⁻¹ ∘ transporte p = id` são provadas;
o exemplo concreto usa `P n = Vect n Bool`.

**Vitrine III — equivalências e univalência finita.** Uma
equivalência é uma função com inversa dos dois lados. `not` é a sua
própria inversa (provado por casos), logo `Bool ≃ Bool`; e não é a
identidade, porque isso daria `True = False`. Enumerando tabelas-
verdade, há 4 funções `Bool → Bool` e exatamente 2 equivalências;
enumerando permutações, `Fin n ≃ Fin n` tem n! equivalências.
Todo caminho `A = B` induz uma equivalência (`idParaEquiv`,
provado). A **univalência** — que `idParaEquiv` é ela mesma uma
equivalência, `(A = B) ≃ (A ≃ B)` — é um **axioma** da HoTT, não um
teorema do Idris 2 puro, e aqui aparece rotulada como axioma. A sua
sombra finita, porém, conta-se: como há 2 equivalências
`Bool ≃ Bool`, com univalência `Bool = Bool` teria 2 caminhos,
`refl` e `ua(not)` — o universo, ele próprio, tem topologia.

**Vitrine IV — o círculo.** S¹ é o tipo indutivo superior com um
ponto base e um laço `loop`; o seu grupo fundamental é ℤ. Idris 2
não tem tipos indutivos superiores, por isso o círculo entra pelo
seu grupo de laços e pela ação de transporte: na cobertura dupla
S¹ → S¹, transportar a fibra `{True, False}` ao longo de `loop`
troca a folha, ao longo de `loop²` volta ao lugar — e a lei de
composição desse transporte é provada por indução nas voltas.
`Ω²S¹` é contrátil por Eckmann–Hilton: π₂(S¹) = 0.

**Vitrine V — esferas combinatórias.** Sⁿ como a fronteira do
(n+1)-simplexo: as k-faces são `C(n+2, k+1)`. Do f-vetor sai
χ(Sⁿ) = 1 + (−1)ⁿ — S⁰ dois pontos (2), S¹ o triângulo oco (0),
S² o tetraedro oco (2), S³ (0) — e os números de Betti são
b₀ = bₙ = 1, os demais 0.

**Vitrine VI — níveis e grafos.** Proposições (nível −1), conjuntos
(nível 0) e tipos contráteis: `Unit` é proposição e contrátil
(provado); `Bool` não é proposição (provado); o singleton
`(y ** x = y)` é contrátil (provado — o espaço de caminhos com
origem fixa contrai-se). O **teorema de Hedberg** é provado na
íntegra: igualdade decidível implica UIP, logo `Bool` e `Nat` são
conjuntos. Grafos entram como espaços de dimensão 1: π₀ conta
componentes e o posto de π₁ é E − V + C — figura-oito 2, teta 2,
K4 3, árvore 0.

## Ressalvas

- **Univalência é axioma.** Nada neste repositório a postula em
  código; ela é enunciada e a sua consequência finita é contada.
  Quem quiser a univalência como princípio computacional deve olhar
  para o Agda cúbico ou para o Lean com axiomas declarados.
- **S¹ é modelado, não construído.** Idris 2 não tem tipos
  indutivos superiores; o círculo aparece pelo grupo de laços ℤ e
  pela ação de transporte na cobertura dupla, com a lei de
  composição provada. π₂(S¹) = 0 (Eckmann–Hilton) é enunciado, não
  formalizado.
- **Provas são conferidas na compilação.** As verificações marcadas
  "(prova)" nos testes internos referenciam os termos de prova: se
  a afirmação fosse falsa, `src/Main.idr` não compilaria.
- A primeira execução compila o núcleo (e confere as provas); as
  seguintes usam o binário em `build/exec/`, fora do versionamento.

## Testes

```sh
make test
```

80 verificações internas em Idris 2 (provas do grupoide, do transporte,
da equivalência `not`, de Hedberg e do singleton, mais âncoras
calculadas: χ(Sⁿ), f-vetores, n!, cobertura dupla, π₀ e postos de
π₁) e testes de integração em shell, incluindo o `grafico.svg`
byte-idêntico ao gerado pelo núcleo.

## Estrutura

```text
bin/ara399            lançador (localiza Idris 2 e Chez, compila e executa)
src/Main.idr          núcleo completo em Idris 2 (provas e cálculos)
src/web.py            despachante web mínimo (127.0.0.1:3990)
tests/testes.sh       testes de integração
tools/make_gifs.py    gera demo.gif e print.png a partir da demo real
assets/logo.svg       a placa de latão
assets/grafico.svg    χ(Sⁿ), gerado pelo núcleo
assets/demo.gif       a demo, vitrine a vitrine
assets/print.png      a placa com as primeiras linhas
```

## Encerramento da família

A família ARA começou como agentes de matemática, um domínio e uma
linguagem de cada vez, e foi crescendo até esta vitrine. A leva
382–399 é a última, e o 399 é o seu fecho deliberado: depois de
tantas áreas, o objeto final é o fundamento comum a todas — a
igualdade entendida como caminho, o tipo entendido como espaço.
Não há ARA 400. A placa fica na parede, a vitrine fecha-se, e o que
resta é o registo: foi uma boa série. Obrigado a quem a percorreu.

## Licença

MIT — ver [LICENSE](LICENSE).
