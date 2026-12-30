import ArticleCycle
import ArticleFinish
import ArticleFinal

namespace ArticleAfter
open ArticleDispatchEntry

theorem complete : ArticleFinal.AfterLoad := by
  intro n P x
  exact ⟨R P x,entry P x,fun s y a => ArticleCycle.cycle P x s a y,
    fun s y => ArticleFinish.finish P x s y⟩

end ArticleAfter
#print axioms ArticleAfter.complete
