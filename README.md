# Componentes de dos filas y catorce exclusiones en una construcción de Ramsey

**Paired rows and fourteen exclusions in a Ramsey construction**  
Juan Luis Linares Oyarzún · 1.0.0 · 2026-12-29 · [DOI 10.5281/zenodo.25772853](https://doi.org/10.5281/zenodo.25772853)

[Español](Articulo.pdf) · [English](Article.pdf) · [Novedad y antecedentes / Prior work](PRIORIDAD.md) · [Pruebas / Proof index](Indice.lean) · [Registro / Verification](VERIFICACION.txt)

## Resultado

En la construcción con borde D, con a = 2b − 1, b par y todas las componentes de filas de tamaño dos, el sistema de la sección 1 es imposible para **b = 4, 6, 8, 10, 14, 22, 26, 30, 32, 54, 56, 62, 78 y 90**. Son parámetros del borde. No se determinan catorce números de Ramsey. El caso 2 está en el [artículo anterior](https://doi.org/10.5281/zenodo.25769707). Quedan abiertos aquí 12 y 18.

Nuestro equipo dedujo los teoremas específicos del sistema. No hemos podido constatar si alguien ya los publicó. No reivindicamos prioridad. La sección 11 distingue las contribuciones de Juan Luis, Claude, GPT y Codex.

## Result

For bordered construction D, with a = 2b − 1, b even and every row component of size two, the system in Section 1 has no solution for **b = 4, 6, 8, 10, 14, 22, 26, 30, 32, 54, 56, 62, 78 and 90**. These are border parameters. The result does not determine fourteen Ramsey numbers. Case 2 belongs to the [previous paper](https://doi.org/10.5281/zenodo.25769707). Cases 12 and 18 remain open here.

Our team derived the theorems specific to this system. We have been unable to establish whether anyone has already published them. We make no claim of priority. Section 11 describes the contributions of Juan Luis, Claude, GPT and Codex.

## Lean 4

Lean 4.29.1 · Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Desde esta carpeta, con elan y Git disponibles, ejecute lo siguiente. With elan and Git available, run the following from this directory.

```bash
lake exe cache get
bash verificar.sh
```

Se puede fijar `MATHLIB_PROYECTO` a otra instalación con el mismo commit de Mathlib y sus dependencias compiladas. Se recompilan los 21 módulos en una carpeta nueva, se verifica cada uno con leanchecker y se consultan los axiomas de 76 declaraciones. El núcleo decide la tabla sin usar el compilador nativo.

Set `MATHLIB_PROYECTO` to reuse another project with the same Mathlib revision and built dependencies. The script recompiles the 21 modules in a fresh directory, replays each with leanchecker and checks the axioms of 76 declarations. The kernel decides the arithmetic table without native compilation.

| Prueba / Proof | Entrada principal / Main entry |
|---|---|
| Paridad de R / R parity | `HadamardPair.offOdd` |
| L1–L5, L8 | `L1`, `L2`, `L3fromH`, `L4`, `L5`, `L8` |
| Ecuaciones por bloque / Block equations | `reduceBlocks`, `supportRestriction`, `familyEquations` |
| Divisibilidad, tamaños / Divisibility, sizes | `blockDivisibility`, `WeightBlock.oddSize`, `TraceSlot.evenResidues` |
| V, L6, W | `Lattice.V_characteristic`, `L6_changeBasis`, `W` |
| Criba / Sieve | `table`, `eliminate` |
| Orden 14 / Order 14 | `wrongWeight`, `cut14` |

**Alcance.** Los nombres están en el espacio Pares. El teorema eliminate parte de ComponentData y una representación por dos cuadrados. La construcción de los datos a partir de las matrices combina pruebas Lean y argumentos del texto. V incluye hipótesis de dualidad, W parte de un polinomio cuadrado y formaliza la divisibilidad de t. Los resultados externos y los pasos en papel están en la sección 11. Para b = 56 se usa expresamente [la inexistencia del plano de orden 10](https://arxiv.org/abs/2012.04715).

**Scope.** Names are in namespace Pares. The theorem eliminate starts from ComponentData and a two-square representation. Building these data from the matrices combines Lean proofs with arguments in the text. V includes duality assumptions. W assumes a square polynomial and formalizes divisibility of t. Section 11 specifies external and paper steps. For b = 56 the [nonexistence of the order-10 plane](https://arxiv.org/abs/2012.04715) is explicit.

## Recuento de orden 14 / Order-14 enumeration

Descargue [Datos_14_v1.0.0.zip](https://zenodo.org/records/25772853/files/Datos_14_v1.0.0.zip?download=1) junto a este README. Se necesitan C11, C++20, awk, shasum y unzip. Download that file beside this README. C11, C++20, awk, shasum and unzip are required.

```bash
bash recuento/comprobar.sh Datos_14_v1.0.0.zip
```

El control rápido verifica las 234 huellas, genera las clases de A, comprueba la cobertura de signos, contrasta el registro de las 1.198 orientaciones y lee las 2.660 salidas en Lean. Para regenerar además todas las U, añada `full` al final del comando. Es una búsqueda larga. Consulte [los detalles](recuento/README.md).

The quick check verifies 234 digests, generates the classes of A, checks sign coverage, accounts for the 1,198 orientations and reads the 2,660 outputs in Lean. Append `full` to regenerate all U as well. This is a long computation. See [details](recuento/README.md).

## Licencias / Licenses

© 2026 Juan Luis Linares Oyarzún. Artículos, documentación y datos / articles, documentation and data [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Código, incluidos los módulos Lean / code, including Lean modules [Apache 2.0](LICENSE-Apache-2.0.txt). BordeDBase, BordeDNucleo y BordeDRango se reutilizan sin cambios de [Linares Oyarzún, 2026](https://doi.org/10.5281/zenodo.25769707) bajo Apache 2.0. These three modules are reused unchanged under Apache 2.0.
